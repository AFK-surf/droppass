#if defined(__APPLE__)
#include <TargetConditionals.h>
#endif

#if !defined(__APPLE__) || !TARGET_OS_OSX
int droppass_touch_capable(void) { return 0; }

void droppass_touch_forget(const char *vault_id) { (void)vault_id; }

int droppass_touch_available(const char *vault_id) {
    (void)vault_id;
    return 0;
}

int droppass_touch_save(const char *vault_id, const unsigned char *keys, int length) {
    (void)vault_id; (void)keys; (void)length;
    return 0;
}

int droppass_touch_read(const char *vault_id, unsigned char *output, int length) {
    (void)vault_id; (void)output; (void)length;
    return 0;
}
#endif
