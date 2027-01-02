#ifndef DROPPASS_HOST_BRIDGE_H
#define DROPPASS_HOST_BRIDGE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __OBJC__
#import <Foundation/Foundation.h>
#import <UIKit/UIKit.h>

/// Handles a `droppass://auth/callback` URL from either `UISceneDelegate` or
/// legacy `UIApplicationDelegate` (`application:openURL:options:`), buffering it
/// for cold-start retrieval and posting `{"link": ...}` to Invar's system channel.
/// Never logs query parameters (OAuth `code`/`state`).
BOOL droppass_ios_handle_url(NSURL *url);
#endif

#ifdef __cplusplus
extern "C" {
#endif

int64_t droppass_platform_storage_path(uint8_t *buf, int64_t cap);
int64_t droppass_platform_read_key_bundle(uint8_t *buf, int64_t cap,
                                          uint8_t *err_buf, int64_t err_cap);
int32_t droppass_platform_auth_check(void);
int32_t droppass_platform_register_push(void);
int64_t droppass_platform_take_pending_oauth_url(uint8_t *buf, int64_t cap);
void droppass_platform_log_error(const uint8_t *msg, int64_t msg_len);

#ifdef __cplusplus
}
#endif

#endif
