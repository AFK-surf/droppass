#include <winsock2.h>
#include <afunix.h>
#include <windows.h>
#include <aclapi.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef IO_REPARSE_TAG_AF_UNIX
#define IO_REPARSE_TAG_AF_UNIX 0x80000023
#endif

/* Use Pion's native poller-compatible loopback wake pair. */
extern int64_t pion_poll_wakeup_open(void *world);
extern int32_t pion_poll_wakeup_signal(void *world, int32_t writer);

static INIT_ONCE winsock_once = INIT_ONCE_STATIC_INIT;

static BOOL CALLBACK initialize_winsock(PINIT_ONCE once, PVOID argument, PVOID *context) {
    (void)once;
    (void)argument;
    (void)context;
    WSADATA data;
    return WSAStartup(MAKEWORD(2, 2), &data) == 0;
}

static wchar_t *wide_path(const char *path, int len) {
    if (len <= 0 || memchr(path, '\0', (size_t)len)) return NULL;
    int size = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, len, NULL, 0);
    if (!size) return NULL;
    wchar_t *wide = calloc((size_t)size + 1, sizeof(*wide));
    if (!wide) return NULL;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, len, wide, size) != size) {
        free(wide);
        return NULL;
    }
    return wide;
}

static TOKEN_USER *process_user(HANDLE process) {
    HANDLE token;
    if (!OpenProcessToken(process, TOKEN_QUERY, &token)) return NULL;
    DWORD bytes = 0;
    GetTokenInformation(token, TokenUser, NULL, 0, &bytes);
    TOKEN_USER *user = bytes ? malloc(bytes) : NULL;
    if (user && !GetTokenInformation(token, TokenUser, user, bytes, &bytes)) {
        free(user);
        user = NULL;
    }
    CloseHandle(token);
    return user;
}

static BOOL private_acl(HANDLE file, PSID user) {
    PSID owner = NULL;
    PACL dacl = NULL;
    PSECURITY_DESCRIPTOR security = NULL;
    if (GetSecurityInfo(file, SE_FILE_OBJECT, OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
                        &owner, NULL, &dacl, NULL, &security) != ERROR_SUCCESS) return FALSE;
    BOOL valid = owner && EqualSid(owner, user) && dacl;
    BOOL owner_allowed = FALSE;
    for (DWORD index = 0; valid && index < dacl->AceCount; index++) {
        void *raw;
        if (!GetAce(dacl, index, &raw)) {
            valid = FALSE;
            break;
        }
        const ACCESS_ALLOWED_ACE *ace = raw;
        valid = ace->Header.AceType == ACCESS_ALLOWED_ACE_TYPE && EqualSid((PSID)&ace->SidStart, user);
        owner_allowed |= valid && !(ace->Header.AceFlags & INHERIT_ONLY_ACE);
    }
    LocalFree(security);
    return valid && owner_allowed;
}

enum object_kind { PRIVATE_DIRECTORY, PRIVATE_REGULAR, PRIVATE_SOCKET };

static BOOL object_kind_matches(HANDLE file, enum object_kind kind) {
    FILE_ATTRIBUTE_TAG_INFO attributes;
    if (!GetFileInformationByHandleEx(file, FileAttributeTagInfo, &attributes, sizeof(attributes))) return FALSE;
    DWORD relevant = attributes.FileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT);
    switch (kind) {
    case PRIVATE_DIRECTORY:
        if (relevant != FILE_ATTRIBUTE_DIRECTORY) return FALSE;
        break;
    case PRIVATE_REGULAR:
        if (relevant) return FALSE;
        break;
    case PRIVATE_SOCKET:
        if (relevant != FILE_ATTRIBUTE_REPARSE_POINT || attributes.ReparseTag != IO_REPARSE_TAG_AF_UNIX) return FALSE;
        break;
    }
    return TRUE;
}

static BOOL private_object(HANDLE file, PSID user, enum object_kind kind) {
    return object_kind_matches(file, kind) && private_acl(file, user);
}

static BOOL private_descriptor(PSID user, DWORD inheritance, SECURITY_DESCRIPTOR *descriptor, PACL *acl) {
    EXPLICIT_ACCESSW entry = {0};
    entry.grfAccessPermissions = FILE_ALL_ACCESS;
    entry.grfAccessMode = SET_ACCESS;
    entry.grfInheritance = inheritance;
    BuildTrusteeWithSidW(&entry.Trustee, user);
    return SetEntriesInAclW(1, &entry, NULL, acl) == ERROR_SUCCESS &&
        InitializeSecurityDescriptor(descriptor, SECURITY_DESCRIPTOR_REVISION) &&
        SetSecurityDescriptorOwner(descriptor, user, FALSE) &&
        SetSecurityDescriptorDacl(descriptor, TRUE, *acl, FALSE) &&
        SetSecurityDescriptorControl(descriptor, SE_DACL_PROTECTED, SE_DACL_PROTECTED);
}

static HANDLE open_object(const wchar_t *path, DWORD access, DWORD sharing, DWORD creation) {
    return CreateFileW(path, access, sharing, NULL, creation,
                       FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
}

int droppass_private_dir(const char *path, int len) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    BOOL ok = FALSE;
    if (wide && user) {
        PACL acl = NULL;
        SECURITY_DESCRIPTOR descriptor;
        SECURITY_ATTRIBUTES attributes = {sizeof(attributes), &descriptor, FALSE};
        if (private_descriptor(user->User.Sid, SUB_CONTAINERS_AND_OBJECTS_INHERIT, &descriptor, &acl) &&
            (CreateDirectoryW(wide, &attributes) || GetLastError() == ERROR_ALREADY_EXISTS)) {
            HANDLE dir = open_object(wide, READ_CONTROL | FILE_READ_ATTRIBUTES,
                                     FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, OPEN_EXISTING);
            if (dir != INVALID_HANDLE_VALUE) {
                ok = private_object(dir, user->User.Sid, PRIVATE_DIRECTORY);
                CloseHandle(dir);
            }
        }
        LocalFree(acl);
    }
    free(user);
    free(wide);
    return ok ? 0 : -1;
}

int droppass_private_file(const char *path, int len) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    BOOL ok = FALSE;
    if (wide && user) {
        HANDLE file = open_object(wide, READ_CONTROL | FILE_READ_ATTRIBUTES,
                                   FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, OPEN_EXISTING);
        if (file != INVALID_HANDLE_VALUE) {
            ok = private_object(file, user->User.Sid, PRIVATE_REGULAR);
            CloseHandle(file);
        }
    }
    free(user);
    free(wide);
    return ok ? 0 : -1;
}

static HANDLE open_private_regular(const wchar_t *path, PSID user, DWORD sharing, DWORD creation) {
    PACL acl = NULL;
    SECURITY_DESCRIPTOR descriptor;
    SECURITY_ATTRIBUTES attributes = {sizeof(attributes), &descriptor, FALSE};
    HANDLE file = INVALID_HANDLE_VALUE;
    if (private_descriptor(user, NO_INHERITANCE, &descriptor, &acl)) {
        file = CreateFileW(path, GENERIC_READ | GENERIC_WRITE, sharing, &attributes, creation,
                           FILE_FLAG_OPEN_REPARSE_POINT, NULL);
        if (file != INVALID_HANDLE_VALUE && !private_object(file, user, PRIVATE_REGULAR)) {
            CloseHandle(file);
            file = INVALID_HANDLE_VALUE;
        }
    }
    LocalFree(acl);
    return file;
}

int droppass_create_private_file(const char *path, int len, int exclusive) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    HANDLE file = INVALID_HANDLE_VALUE;
    if (wide && user)
        file = open_private_regular(wide, user->User.Sid, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                    exclusive ? CREATE_NEW : OPEN_ALWAYS);
    free(user);
    free(wide);
    if (file == INVALID_HANDLE_VALUE) return -1;
    CloseHandle(file);
    return 0;
}

int droppass_instance_lock(const char *path, int len) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    int fd = -1;
    if (wide && user) {
        HANDLE file = open_private_regular(wide, user->User.Sid, 0, OPEN_ALWAYS);
        if (file != INVALID_HANDLE_VALUE) {
            if ((uintptr_t)file <= INT_MAX)
                fd = (int)(uintptr_t)file;
            else
                CloseHandle(file);
        }
    }
    free(user);
    free(wide);
    return fd;
}

void droppass_lock_close(int fd) {
    if (fd >= 0) CloseHandle((HANDLE)(uintptr_t)fd);
}

static BOOL path_address(const char *path, int len, SOCKADDR_UN *address) {
    if (len <= 0 || (size_t)len >= sizeof(address->sun_path) ||
        memchr(path, '\0', (size_t)len)) return FALSE;
    memset(address, 0, sizeof(*address));
    address->sun_family = AF_UNIX;
    memcpy(address->sun_path, path, (size_t)len);
    return TRUE;
}

static BOOL socket_file(const char *path, int len, BOOL remove, BOOL missing_ok) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    BOOL ok = FALSE;
    if (wide && user) {
        DWORD access = READ_CONTROL | FILE_READ_ATTRIBUTES | (remove ? DELETE : 0);
        HANDLE file = open_object(wide, access,
                                  FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, OPEN_EXISTING);
        if (file != INVALID_HANDLE_VALUE) {
            ok = private_object(file, user->User.Sid, PRIVATE_SOCKET);
            if (ok && remove) {
                FILE_DISPOSITION_INFO disposition = {TRUE};
                ok = SetFileInformationByHandle(file, FileDispositionInfo, &disposition, sizeof(disposition));
            }
            CloseHandle(file);
        } else {
            ok = missing_ok && GetLastError() == ERROR_FILE_NOT_FOUND;
        }
    }
    free(user);
    free(wide);
    return ok;
}

/* Winsock creates the filesystem entry itself. Apply its private descriptor
 * while the listener is still unpublished and the private directory is locked. */
static BOOL protect_bound_socket(const char *path, int len) {
    wchar_t *wide = wide_path(path, len);
    TOKEN_USER *user = process_user(GetCurrentProcess());
    BOOL ok = FALSE;
    if (wide && user) {
        HANDLE file = open_object(wide, READ_CONTROL | FILE_READ_ATTRIBUTES | WRITE_OWNER | WRITE_DAC,
                                  FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, OPEN_EXISTING);
        if (file != INVALID_HANDLE_VALUE) {
            PACL acl = NULL;
            SECURITY_DESCRIPTOR descriptor;
            if (object_kind_matches(file, PRIVATE_SOCKET) &&
                private_descriptor(user->User.Sid, NO_INHERITANCE, &descriptor, &acl)) {
                ok = SetSecurityInfo(file, SE_FILE_OBJECT, OWNER_SECURITY_INFORMATION |
                                     DACL_SECURITY_INFORMATION | PROTECTED_DACL_SECURITY_INFORMATION,
                                     user->User.Sid, NULL, acl, NULL) == ERROR_SUCCESS &&
                    private_object(file, user->User.Sid, PRIVATE_SOCKET);
            }
            LocalFree(acl);
            CloseHandle(file);
        }
    }
    free(user);
    free(wide);
    return ok;
}

static SOCKET unix_socket(void) {
    if (!InitOnceExecuteOnce(&winsock_once, initialize_winsock, NULL, NULL)) return INVALID_SOCKET;
    return WSASocketW(AF_UNIX, SOCK_STREAM, 0, NULL, 0, WSA_FLAG_NO_HANDLE_INHERIT);
}

static int closed_socket(SOCKET socket) {
    if (socket != INVALID_SOCKET) closesocket(socket);
    return -1;
}

int droppass_peer_pid(int fd) {
    u_long pid = 0;
    if (fd < 0 || ioctlsocket((SOCKET)fd, SIO_AF_UNIX_GETPEERPID, &pid) != 0 || pid > INT_MAX)
        return 0;
    return (int)pid;
}

static BOOL authenticated_peer(int fd) {
    int pid = droppass_peer_pid(fd);
    if (!pid) return FALSE;
    HANDLE process = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)pid);
    if (!process) return FALSE;
    TOKEN_USER *own = process_user(GetCurrentProcess());
    TOKEN_USER *peer = process_user(process);
    BOOL ok = own && peer && EqualSid(own->User.Sid, peer->User.Sid);
    free(peer);
    free(own);
    CloseHandle(process);
    return ok;
}

static BOOL nonblocking(SOCKET socket) {
    u_long enabled = 1;
    return ioctlsocket(socket, FIONBIO, &enabled) == 0;
}

int droppass_unix_listen(const char *path, int len) {
    SOCKADDR_UN address;
    if (!path_address(path, len, &address) || !socket_file(path, len, TRUE, TRUE)) return -1;
    SOCKET listener = unix_socket();
    if (listener > INT_MAX || bind(listener, (SOCKADDR *)&address, sizeof(address)) != 0)
        return closed_socket(listener);
    if (!protect_bound_socket(path, len) || listen(listener, SOMAXCONN) != 0 || !nonblocking(listener)) {
        closed_socket(listener);
        socket_file(path, len, TRUE, FALSE);
        return -1;
    }
    return (int)listener;
}

static void trace_ipc(const char *stage, unsigned long status) {
    if (getenv("DROPPASS_WINDOWS_IPC_FIXTURE"))
        fprintf(stderr, "Droppass Windows IPC: %s (status %lu)\n", stage, status);
}

int droppass_unix_connect(const char *path, int len) {
    SOCKADDR_UN address;
    if (!path_address(path, len, &address)) {
        trace_ipc("address length or encoding", (unsigned long)len);
        return -1;
    }
    if (!socket_file(path, len, FALSE, FALSE)) {
        trace_ipc("socket file permission check", GetLastError());
        return -1;
    }
    SOCKET peer = unix_socket();
    if (peer > INT_MAX || connect(peer, (SOCKADDR *)&address, sizeof(address)) != 0) {
        trace_ipc("Winsock connect", (unsigned long)WSAGetLastError());
        return closed_socket(peer);
    }
    if (!authenticated_peer((int)peer)) {
        trace_ipc("server peer identity check", (unsigned long)WSAGetLastError());
        return closed_socket(peer);
    }
    if (!nonblocking(peer)) return closed_socket(peer);
    return (int)peer;
}

static BOOL wait_socket(int fd, SHORT events, int stop) {
    WSAPOLLFD fds[] = {{(SOCKET)fd, events, 0}, {(SOCKET)stop, POLLIN, 0}};
    int result;
    do result = WSAPoll(fds, stop < 0 ? 1 : 2, -1);
    while (result == SOCKET_ERROR && WSAGetLastError() == WSAEINTR);
    return result > 0 && !fds[1].revents && (fds[0].revents & events);
}

static BOOL retry_socket(void) {
    int error = WSAGetLastError();
    return error == WSAEWOULDBLOCK || error == WSAEINTR;
}

int droppass_unix_accept(int listener, int stop) {
    while (wait_socket(listener, POLLIN, stop)) {
        SOCKET peer = accept((SOCKET)listener, NULL, NULL);
        if (peer == INVALID_SOCKET) {
            if (retry_socket()) continue;
            return -1;
        }
        if (peer <= INT_MAX && SetHandleInformation((HANDLE)peer, HANDLE_FLAG_INHERIT, 0) &&
            authenticated_peer((int)peer) && nonblocking(peer)) return (int)peer;
        closed_socket(peer);
    }
    return -1;
}

int droppass_unix_recv(int fd, int stop, void *data, int offset, int len) {
    while (wait_socket(fd, POLLIN, stop)) {
        int count = recv((SOCKET)fd, (char *)data + offset, len, 0);
        if (count >= 0 || !retry_socket()) return count;
    }
    return -1;
}

int droppass_unix_send(int fd, int stop, const void *data, int offset, int len) {
    while (wait_socket(fd, POLLOUT, stop)) {
        int count = send((SOCKET)fd, (const char *)data + offset, len, 0);
        if (count >= 0 || !retry_socket()) return count;
    }
    return -1;
}

int droppass_stop_pipe(int *reader, int *writer) {
    int64_t pair = pion_poll_wakeup_open(NULL);
    if (pair < 0) return -1;
    *reader = (int)(pair >> 32);
    *writer = (int)(uint32_t)pair;
    return 0;
}

int droppass_notify(int fd) {
    return pion_poll_wakeup_signal(NULL, fd) ? 0 : -1;
}

int droppass_wait_for_decision(int peer, int stop, int reply) {
    WSAPOLLFD fds[] = {{(SOCKET)peer, POLLIN, 0}, {(SOCKET)reply, POLLIN, 0},
                     {(SOCKET)stop, POLLIN, 0}};
    int result;
    do result = WSAPoll(fds, stop < 0 ? 2 : 3, -1);
    while (result == SOCKET_ERROR && WSAGetLastError() == WSAEINTR);
    if (result <= 0 || fds[0].revents || fds[2].revents || !(fds[1].revents & POLLIN)) return 0;
    char signal;
    return recv((SOCKET)reply, &signal, sizeof(signal), 0) == sizeof(signal);
}

void droppass_fd_close(int fd) {
    if (fd >= 0) closesocket((SOCKET)fd);
}

void droppass_unix_remove(const char *path, int len) {
    socket_file(path, len, TRUE, FALSE);
}
