#include <stdint.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <stdlib.h>
#include <windows.h>

static wchar_t *utf8_to_wide_strict(const char *s) {
    if (!s || !*s) return NULL;
    int need = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (need <= 0) return NULL;
    wchar_t *out = (wchar_t *)malloc((size_t)need * sizeof(wchar_t));
    if (!out) return NULL;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, out, need) != need) {
        free(out);
        return NULL;
    }
    return out;
}

int32_t droppass_win_replace_file(const char *target, const char *replacement, const char *backup) {
    wchar_t *wt = utf8_to_wide_strict(target);
    wchar_t *wr = utf8_to_wide_strict(replacement);
    wchar_t *wb = (backup && *backup) ? utf8_to_wide_strict(backup) : NULL;
    if (!wt || !wr || (backup && *backup && !wb)) {
        free(wt);
        free(wr);
        free(wb);
        return -87; /* ERROR_INVALID_PARAMETER */
    }
    BOOL ok = ReplaceFileW(wt, wr, wb, REPLACEFILE_IGNORE_MERGE_ERRORS, NULL, NULL);
    DWORD err = ok ? 0 : GetLastError();
    free(wt);
    free(wr);
    free(wb);
    return ok ? 0 : -(int32_t)(err ? err : 1);
}
#else
int32_t droppass_win_replace_file(const char *target, const char *replacement, const char *backup) {
    (void)target;
    (void)replacement;
    (void)backup;
    return -38; /* ENOSYS */
}
#endif
