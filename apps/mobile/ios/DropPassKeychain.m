#import "DropPassKeychain.h"

#import <Foundation/Foundation.h>
#import <Security/Security.h>
#include <stdio.h>
#include <string.h>

static NSString *const kDropPassKeychainService = @"ai.droppass.mobile.vault-key";
static NSString *const kDropPassVaultBundleAccount = @"device-key-bundle-v1";
static NSString *const kDropPassDeviceSeedAccount = @"device-seed-v1";

static void dp_write_err(char *err_buf, size_t err_cap, const char *msg) {
  if (!err_buf || err_cap == 0 || !msg) return;
  size_t len = strnlen(msg, err_cap - 1);
  memcpy(err_buf, msg, len);
  err_buf[len] = '\0';
}

static void dp_zero_mem(void *ptr, size_t len) {
  if (!ptr || len == 0) return;
  (void)memset_s(ptr, len, 0, len);
}

static int dp_keychain_query_bytes(NSString *account, uint8_t *out, size_t expected_len,
                                   OSStatus *out_status) {
  NSDictionary *query = @{
    (__bridge id)kSecClass : (__bridge id)kSecClassGenericPassword,
    (__bridge id)kSecAttrService : kDropPassKeychainService,
    (__bridge id)kSecAttrAccount : account,
    (__bridge id)kSecReturnData : @YES,
    (__bridge id)kSecMatchLimit : (__bridge id)kSecMatchLimitOne,
  };
  CFTypeRef result = NULL;
  OSStatus status = SecItemCopyMatching((__bridge CFDictionaryRef)query, &result);
  if (out_status) *out_status = status;
  if (status != errSecSuccess) {
    if (result) CFRelease(result);
    return -1;
  }
  NSData *data = (__bridge_transfer NSData *)result;
  if (![data isKindOfClass:[NSData class]] || data.length != expected_len) {
    return -2;
  }
  memcpy(out, data.bytes, expected_len);
  return (int)expected_len;
}

static int dp_keychain_read_or_create(NSString *account, uint8_t *out, size_t expected_len,
                                      char *err_buf, size_t err_cap) {
  if (!out || expected_len == 0) {
    dp_write_err(err_buf, err_cap, "本机密钥缓冲区无效");
    return -1;
  }
  OSStatus status = errSecSuccess;
  int rc = dp_keychain_query_bytes(account, out, expected_len, &status);
  if (rc == (int)expected_len) {
    return rc;
  }
  if (rc == -2) {
    dp_zero_mem(out, expected_len);
    dp_write_err(err_buf, err_cap, "本机钥匙串密钥长度异常，已拒绝覆盖现有数据");
    return -1;
  }
  if (status != errSecItemNotFound) {
    dp_zero_mem(out, expected_len);
    char msg[160];
    snprintf(msg, sizeof(msg), "无法读取钥匙串密钥（状态码 %d），请解锁设备后重试", (int)status);
    dp_write_err(err_buf, err_cap, msg);
    return -1;
  }

  uint8_t generated[DROPPASS_KEY_BUNDLE_BYTES];
  if (expected_len > sizeof(generated)) {
    dp_write_err(err_buf, err_cap, "请求的本机密钥长度超出支持范围");
    return -1;
  }
  int rng_rc = SecRandomCopyBytes(kSecRandomDefault, expected_len, generated);
  if (rng_rc != errSecSuccess) {
    dp_zero_mem(generated, sizeof(generated));
    dp_write_err(err_buf, err_cap, "无法生成安全的本机随机密钥");
    return -1;
  }

  NSData *secret = [NSData dataWithBytes:generated length:expected_len];
  NSDictionary *attrs = @{
    (__bridge id)kSecClass : (__bridge id)kSecClassGenericPassword,
    (__bridge id)kSecAttrService : kDropPassKeychainService,
    (__bridge id)kSecAttrAccount : account,
    // Device-bound only: never synced via iCloud Keychain or backups.
    (__bridge id)kSecAttrAccessible : (__bridge id)kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly,
    (__bridge id)kSecValueData : secret,
  };
  OSStatus add_status = SecItemAdd((__bridge CFDictionaryRef)attrs, NULL);
  if (add_status == errSecDuplicateItem) {
    dp_zero_mem(generated, sizeof(generated));
    OSStatus retry_status = errSecSuccess;
    int retry_rc = dp_keychain_query_bytes(account, out, expected_len, &retry_status);
    if (retry_rc == (int)expected_len) {
      return retry_rc;
    }
    dp_zero_mem(out, expected_len);
    dp_write_err(err_buf, err_cap, "钥匙串并发初始化失败，请重启应用后重试");
    return -1;
  }
  if (add_status != errSecSuccess) {
    dp_zero_mem(generated, sizeof(generated));
    dp_zero_mem(out, expected_len);
    char msg[160];
    snprintf(msg, sizeof(msg), "无法保存本机钥匙串密钥（状态码 %d）", (int)add_status);
    dp_write_err(err_buf, err_cap, msg);
    return -1;
  }
  memcpy(out, generated, expected_len);
  dp_zero_mem(generated, sizeof(generated));
  return (int)expected_len;
}

int droppass_ios_keychain_read_or_create_bundle(uint8_t *out, size_t out_len,
                                                char *err_buf, size_t err_cap) {
  if (out_len != DROPPASS_KEY_BUNDLE_BYTES) {
    dp_write_err(err_buf, err_cap, "本机密钥包长度必须是 96 字节");
    return -1;
  }
  return dp_keychain_read_or_create(kDropPassVaultBundleAccount, out, DROPPASS_KEY_BUNDLE_BYTES,
                                    err_buf, err_cap);
}

int droppass_ios_keychain_read_or_create_seed(uint8_t *out, size_t out_len,
                                              char *err_buf, size_t err_cap) {
  if (out_len != DROPPASS_DEVICE_SEED_BYTES) {
    dp_write_err(err_buf, err_cap, "设备身份种子长度必须是 32 字节");
    return -1;
  }
  return dp_keychain_read_or_create(kDropPassDeviceSeedAccount, out, DROPPASS_DEVICE_SEED_BYTES,
                                    err_buf, err_cap);
}
