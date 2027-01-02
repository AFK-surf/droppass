#ifndef DROPPASS_AUTH_H
#define DROPPASS_AUTH_H

#ifdef __cplusplus
extern "C" {
#endif

/// Evaluates Face ID / Touch ID (falling back to device passcode if biometrics
/// are unavailable or not enrolled). Fails closed: returns 1 only when the OS
/// reports `success == YES && error == nil`, and 0 otherwise.
int droppass_ios_auth_evaluate(const char *reason_utf8);

#ifdef __cplusplus
}
#endif

#endif
