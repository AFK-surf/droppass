#ifndef _WIN32
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE

#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>


static int close_failure(int fd) {
    if (fd >= 0) close(fd);
    return -1;
}

static int path_address(const char *path, int len, struct sockaddr_un *address) {
    if (len <= 0 || (size_t)len >= sizeof(address->sun_path) ||
        memchr(path, '\0', (size_t)len) != NULL) return -1;
    memset(address, 0, sizeof(*address));
    address->sun_family = AF_UNIX;
    memcpy(address->sun_path, path, (size_t)len);
    return 0;
}

static char *path_copy(const char *path, int len) {
    if (len <= 0 || memchr(path, '\0', (size_t)len) != NULL) return NULL;
    return strndup(path, (size_t)len);
}

int droppass_private_dir(const char *path, int len) {
    char *dir = path_copy(path, len);
    if (!dir) return -1;
    if (mkdir(dir, S_IRWXU) < 0 && errno != EEXIST) {
        free(dir);
        return -1;
    }
    struct stat status;
    int ok = lstat(dir, &status) == 0 && S_ISDIR(status.st_mode) &&
        status.st_uid == geteuid() && (status.st_mode & (S_IRWXG | S_IRWXO)) == 0;
    free(dir);
    return ok ? 0 : -1;
}

int droppass_private_file(const char *path, int len) {
    char *name = path_copy(path, len);
    if (!name) return -1;
    struct stat status;
    int ok = lstat(name, &status) == 0 && S_ISREG(status.st_mode) &&
        status.st_uid == geteuid() && (status.st_mode & (S_IRWXG | S_IRWXO)) == 0;
    free(name);
    return ok ? 0 : -1;
}

int droppass_create_private_file(const char *path, int len, int exclusive) {
    char *name = path_copy(path, len);
    if (!name) return -1;
    int flags = O_CLOEXEC | O_CREAT | O_NOFOLLOW | O_RDWR | O_NONBLOCK;
    int fd = open(name, flags | (exclusive ? O_EXCL : 0), S_IRUSR | S_IWUSR);
    free(name);
    if (fd < 0) return -1;
    struct stat status;
    int ok = fstat(fd, &status) == 0 && S_ISREG(status.st_mode) &&
        status.st_uid == geteuid() && (status.st_mode & (S_IRWXG | S_IRWXO)) == 0;
    close(fd);
    return ok ? 0 : -1;
}

int droppass_instance_lock(const char *path, int len) {
    char *name = path_copy(path, len);
    if (!name) return -1;
    int fd = open(name, O_CLOEXEC | O_CREAT | O_NOFOLLOW | O_RDWR, S_IRUSR | S_IWUSR);
    free(name);
    if (fd < 0) return -1;
    struct stat status;
    if (fstat(fd, &status) != 0 || !S_ISREG(status.st_mode) ||
        status.st_uid != geteuid() || (status.st_mode & (S_IRWXG | S_IRWXO)) != 0 ||
        flock(fd, LOCK_EX | LOCK_NB) != 0) return close_failure(fd);
    return fd;
}

static int authenticated_peer(int fd) {
#ifdef __linux__
    struct ucred cred;
    socklen_t size = sizeof(cred);
    return getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cred, &size) == 0 &&
        size == sizeof(cred) && cred.uid == geteuid();
#else
    uid_t uid;
    gid_t gid;
    return getpeereid(fd, &uid, &gid) == 0 && uid == geteuid();
#endif
}

static int set_nonblock(int fd) {
    int flags = fcntl(fd, F_GETFL);
    return flags < 0 ? -1 : fcntl(fd, F_SETFL, flags | O_NONBLOCK);
}

static int configure_socket(int fd) {
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) return -1;
#ifdef SO_NOSIGPIPE
    int enabled = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof(enabled)) != 0) return -1;
#endif
    return 0;
}

int droppass_unix_listen(const char *path, int len) {
    struct sockaddr_un address;
    if (path_address(path, len, &address) != 0) return -1;
    struct stat status;
    if (lstat(address.sun_path, &status) == 0) {
        if (!S_ISSOCK(status.st_mode) || status.st_uid != geteuid() ||
            unlink(address.sun_path) != 0) return -1;
    } else if (errno != ENOENT) {
        return -1;
    }
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    if (configure_socket(fd) != 0 || set_nonblock(fd) != 0 ||
        bind(fd, (const struct sockaddr *)&address, sizeof(address)) != 0) {
        return close_failure(fd);
    }
    if (chmod(address.sun_path, S_IRUSR | S_IWUSR) != 0 || listen(fd, SOMAXCONN) != 0) {
        unlink(address.sun_path);
        return close_failure(fd);
    }
    return fd;
}

int droppass_unix_connect(const char *path, int len) {
    struct sockaddr_un address;
    if (path_address(path, len, &address) != 0) return -1;
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    if (configure_socket(fd) != 0 ||
        connect(fd, (const struct sockaddr *)&address, sizeof(address)) != 0 ||
        !authenticated_peer(fd) || set_nonblock(fd) != 0) {
        return close_failure(fd);
    }
    return fd;
}

static int wait_readable(int fd, int stop) {
    struct pollfd descriptors[] = {{.fd = fd, .events = POLLIN}, {.fd = stop, .events = POLLIN}};
    int ready;
    do ready = poll(descriptors, sizeof(descriptors) / sizeof(descriptors[0]), -1);
    while (ready < 0 && errno == EINTR);
    return ready > 0 && !descriptors[1].revents && descriptors[0].revents & POLLIN;
}

int droppass_unix_accept(int listener, int stop) {
    while (wait_readable(listener, stop)) {
        int fd = accept(listener, NULL, NULL);
        if (fd >= 0) {
            if (configure_socket(fd) != 0 || !authenticated_peer(fd) || set_nonblock(fd) != 0) {
                close(fd);
                continue;
            }
            return fd;
        }
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) break;
    }
    return -1;
}

int droppass_unix_recv(int fd, int stop, void *data, int offset, int len) {
    while (wait_readable(fd, stop)) {
        ssize_t count = recv(fd, (char *)data + offset, (size_t)len, 0);
        if (count >= 0) return (int)count;
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) break;
    }
    return -1;
}

int droppass_unix_send(int fd, int stop, const void *data, int offset, int len) {
    int flags = MSG_DONTWAIT;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    for (;;) {
        struct pollfd descriptors[] = {{.fd = fd, .events = POLLOUT}, {.fd = stop, .events = POLLIN}};
        int ready;
        do ready = poll(descriptors, sizeof(descriptors) / sizeof(descriptors[0]), -1);
        while (ready < 0 && errno == EINTR);
        if (ready <= 0 || descriptors[1].revents || !(descriptors[0].revents & POLLOUT)) return -1;
        ssize_t count = send(fd, (const char *)data + offset, (size_t)len, flags);
        if (count >= 0) return (int)count;
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) return -1;
    }
}

int droppass_stop_pipe(int *read_fd, int *write_fd) {
    int pair[2];
    if (pipe(pair) != 0) return -1;
    if (fcntl(pair[0], F_SETFD, FD_CLOEXEC) < 0 || fcntl(pair[1], F_SETFD, FD_CLOEXEC) < 0) {
        close(pair[0]);
        close(pair[1]);
        return -1;
    }
    *read_fd = pair[0];
    *write_fd = pair[1];
    return 0;
}

void droppass_fd_close(int fd) {
    if (fd >= 0) close(fd);
}

void droppass_unix_remove(const char *path, int len) {
    struct sockaddr_un address;
    if (path_address(path, len, &address) == 0) unlink(address.sun_path);
}

int droppass_notify(int fd) {
    const char signal = 1;
    ssize_t count;
    do count = write(fd, &signal, sizeof(signal));
    while (count < 0 && errno == EINTR);
    return count == sizeof(signal) ? 0 : -1;
}

int droppass_wait_for_decision(int peer, int stop, int reply) {
    struct pollfd descriptors[] = {
        {.fd = peer, .events = POLLIN},
        {.fd = stop, .events = POLLIN},
        {.fd = reply, .events = POLLIN}
    };
    int ready;
    do ready = poll(descriptors, sizeof(descriptors) / sizeof(descriptors[0]), -1);
    while (ready < 0 && errno == EINTR);
    if (ready <= 0 || descriptors[0].revents || descriptors[1].revents ||
        !(descriptors[2].revents & POLLIN)) return 0;
    char ignored;
    ssize_t count;
    do count = read(reply, &ignored, sizeof(ignored));
    while (count < 0 && errno == EINTR);
    return count == sizeof(ignored);
}

int droppass_peer_pid(int fd) {
#if defined(__APPLE__)
    pid_t pid = 0;
    socklen_t size = sizeof(pid);
    return getsockopt(fd, SOL_LOCAL, LOCAL_PEERPID, &pid, &size) == 0 ? (int)pid : 0;
#elif defined(__linux__)
    struct ucred credential;
    socklen_t size = sizeof(credential);
    return getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &credential, &size) == 0 ? (int)credential.pid : 0;
#else
    (void)fd;
    return 0;
#endif
}

void droppass_lock_close(int fd) { droppass_fd_close(fd); }
#endif
