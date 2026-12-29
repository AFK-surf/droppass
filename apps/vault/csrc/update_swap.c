#if defined(__linux__)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <sys/syscall.h>
#include <unistd.h>
#ifndef RENAME_EXCHANGE
#define RENAME_EXCHANGE (1U << 1)
#endif
#elif defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#include <errno.h>
#include <stdio.h>
#include <unistd.h>
#elif defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <unistd.h>
#endif

#include <stdlib.h>
#include <string.h>

static char *dup_path(const char *s, int len) {
    if (!s || len <= 0 || memchr(s, '\0', (size_t)len) != NULL) return NULL;
    char *out = (char *)malloc((size_t)len + 1);
    if (!out) return NULL;
    memcpy(out, s, (size_t)len);
    out[len] = '\0';
    return out;
}

/* Returns: 1 = executable by current user (or Windows), 0 = not executable / error. */
int droppass_is_executable(const char *path, int len) {
#if defined(_WIN32)
    (void)path;
    (void)len;
    return 1;
#else
    char *p = dup_path(path, len);
    if (!p) return 0;
    int ok = (access(p, X_OK) == 0) ? 1 : 0;
    free(p);
    return ok;
#endif
}

/* Returns: 0 = swapped, 1 = unsupported (caller may fall back), -1 = error. */
int droppass_atomic_exchange(const char *a, int a_len, const char *b, int b_len) {
    char *pa = dup_path(a, a_len);
    char *pb = dup_path(b, b_len);
    if (!pa || !pb) {
        free(pa);
        free(pb);
        return -1;
    }
    int rc = 1;
#if defined(__APPLE__)
    rc = (renamex_np(pa, pb, RENAME_SWAP) == 0) ? 0 : -1;
#elif defined(__linux__) && defined(SYS_renameat2)
    if (syscall(SYS_renameat2, AT_FDCWD, pa, AT_FDCWD, pb, (unsigned int)RENAME_EXCHANGE) == 0) {
        rc = 0;
    } else if (errno == ENOSYS || errno == EINVAL) {
        rc = 1;
    } else {
        rc = -1;
    }
#endif
    free(pa);
    free(pb);
    return rc;
}

#if defined(_WIN32)
static wchar_t *utf8_to_wide(const char *s, int len) {
    if (!s || len <= 0 || memchr(s, '\0', (size_t)len) != NULL) return NULL;
    int wlen = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, len, NULL, 0);
    if (wlen <= 0) return NULL;
    wchar_t *out = (wchar_t *)malloc(((size_t)wlen + 1) * sizeof(wchar_t));
    if (!out) return NULL;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, len, out, wlen) != wlen) {
        free(out);
        return NULL;
    }
    out[wlen] = L'\0';
    return out;
}
#endif

/* Returns: 0 = replaced, 1 = unsupported (non-Windows), < 0 = -(int)GetLastError() (or -1). */
int droppass_windows_replace_file(
    const char *target, int target_len,
    const char *replacement, int replacement_len,
    const char *backup, int backup_len
) {
#if defined(_WIN32)
    wchar_t *wt = utf8_to_wide(target, target_len);
    wchar_t *wr = utf8_to_wide(replacement, replacement_len);
    wchar_t *wb = (backup && backup_len > 0) ? utf8_to_wide(backup, backup_len) : NULL;
    if (!wt || !wr || (backup_len > 0 && !wb)) {
        free(wt);
        free(wr);
        free(wb);
        return -1;
    }
    BOOL ok = ReplaceFileW(wt, wr, wb, REPLACEFILE_IGNORE_MERGE_ERRORS, NULL, NULL);
    DWORD err = ok ? 0 : GetLastError();
    free(wt);
    free(wr);
    free(wb);
    if (ok) return 0;
    return (err > 0 && err <= 0x7fffffffUL) ? -(int)err : -1;
#else
    (void)target; (void)target_len;
    (void)replacement; (void)replacement_len;
    (void)backup; (void)backup_len;
    return 1;
#endif
}
