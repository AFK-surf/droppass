#ifndef DROPPASS_KEYCHAIN_H
#define DROPPASS_KEYCHAIN_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/// Size of `droppass_core::VAULT_KEY_BUNDLE_BYTES` (metadata 32B + blob 32B + sync 32B).
enum {
  DROPPASS_KEY_BUNDLE_BYTES = 96,
  DROPPASS_DEVICE_SEED_BYTES = 32
};

/// Reads the device-bound 96-byte vault key bundle from iOS Keychain, or generates
/// and stores a new CSPRNG bundle on first launch (`errSecItemNotFound`).
/// Never synchronizes to iCloud and fails closed on corrupt length or OSStatus errors.
/// Returns `DROPPASS_KEY_BUNDLE_BYTES` (96) on success, or `-1` on failure.
int droppass_ios_keychain_read_or_create_bundle(uint8_t *out, size_t out_len,
                                                char *err_buf, size_t err_cap);

/// Reads or creates the device-bound 32-byte Profile 4 device identity seed in Keychain.
/// Returns `DROPPASS_DEVICE_SEED_BYTES` (32) on success, or `-1` on failure.
int droppass_ios_keychain_read_or_create_seed(uint8_t *out, size_t out_len,
                                              char *err_buf, size_t err_cap);

#ifdef __cplusplus
}
#endif

#endif
