#import "DropPassHostBridge.h"

#import "DropPassAuth.h"
#import "DropPassKeychain.h"
#import "apple_native_api.h"
#import "post_api.h"

#import <Foundation/Foundation.h>
#import <UIKit/UIKit.h>
#import <UserNotifications/UserNotifications.h>
#import <objc/runtime.h>
#import <os/lock.h>
#import <os/log.h>
#include <string.h>

static os_log_t dp_log(void) {
  static os_log_t logger;
  static dispatch_once_t onceToken;
  dispatch_once(&onceToken, ^{
    logger = os_log_create("ai.droppass.mobile", "host");
  });
  return logger;
}

static os_unfair_lock g_oauth_lock = OS_UNFAIR_LOCK_INIT;
static NSString *g_pending_oauth_url = nil;

static BOOL dp_is_oauth_callback(NSURL *url) {
  if (!url) return NO;
  NSString *scheme = url.scheme.lowercaseString;
  NSString *host = url.host.lowercaseString;
  NSString *path = url.path;
  return [scheme isEqualToString:@"droppass"] &&
         [host isEqualToString:@"auth"] &&
         [path isEqualToString:@"/callback"];
}

BOOL droppass_ios_handle_url(NSURL *url) {
  if (!dp_is_oauth_callback(url)) return NO;
  NSString *abs = url.absoluteString;
  if (!abs.length) return NO;

  os_unfair_lock_lock(&g_oauth_lock);
  g_pending_oauth_url = [abs copy];
  os_unfair_lock_unlock(&g_oauth_lock);

  // Log only scheme/host/path — never query parameters (authorization code / state).
  os_log_info(dp_log(), "received OAuth callback %{public}@://%{public}@%{public}@",
              url.scheme, url.host, url.path);

  NSDictionary *payload = @{@"link" : abs};
  NSError *err = nil;
  NSData *json = [NSJSONSerialization dataWithJSONObject:payload options:0 error:&err];
  if (json && !err) {
    mb_post("system", (const char *)json.bytes, json.length, NULL, 0);
  }
  return YES;
}

static BOOL dp_app_delegate_open_url(id self, SEL _cmd, UIApplication *app, NSURL *url,
                                     NSDictionary<UIApplicationOpenURLOptionsKey, id> *options) {
  (void)self;
  (void)_cmd;
  (void)app;
  (void)options;
  return droppass_ios_handle_url(url);
}

static void dp_native_auth_handler(int32_t call_id, uint64_t token, const char *name_utf8,
                                   const char *params_utf8, void *ctx) {
  (void)name_utf8;
  (void)params_utf8;
  (void)ctx;
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    int ok = droppass_ios_auth_evaluate("用于验证身份以批准 DropPass 授权请求");
    mb_host_native_reply(call_id, token, ok, ok ? "{\"ok\":true}" : "authentication failed");
  });
}

static void dp_native_push_handler(int32_t call_id, uint64_t token, const char *name_utf8,
                                   const char *params_utf8, void *ctx) {
  (void)name_utf8;
  (void)params_utf8;
  (void)ctx;
  int rc = droppass_platform_register_push();
  mb_host_native_reply(call_id, token, rc == 1 ? 1 : 0,
                       rc == 1 ? "{\"requested\":true}" : "push registration unavailable");
}

__attribute__((constructor))
static void dp_install_ios_host_hooks(void) {
  mb_host_native_register("droppass.auth.check", dp_native_auth_handler, NULL);
  mb_host_native_register("droppass.push.register", dp_native_push_handler, NULL);

  // Attach legacy `application:openURL:options:` onto Invar's MBAppDelegate only if
  // absent; scene-based URL delivery already flows through MBSceneDelegate's
  // `scene:openURLContexts:` -> `say_link` -> `mb_post("system", {"link": ...})`.
  Class app_delegate_cls = objc_getClass("MBAppDelegate");
  if (app_delegate_cls) {
    SEL sel = @selector(application:openURL:options:);
    if (!class_getInstanceMethod(app_delegate_cls, sel)) {
      class_addMethod(app_delegate_cls, sel, (IMP)dp_app_delegate_open_url, "B@:@@@");
    }
  }
}

int64_t droppass_platform_storage_path(uint8_t *buf, int64_t cap) {
  if (!buf || cap <= 0) return -1;
  @autoreleasepool {
    NSError *err = nil;
    NSFileManager *fm = [NSFileManager defaultManager];
    NSURL *support = [fm URLForDirectory:NSApplicationSupportDirectory
                               inDomain:NSUserDomainMask
                      appropriateForURL:nil
                                 create:YES
                                  error:&err];
    if (!support || err) {
      os_log_error(dp_log(), "failed to resolve Application Support directory");
      return -1;
    }
    NSURL *dir = [support URLByAppendingPathComponent:@"ai.droppass.mobile" isDirectory:YES];
    NSDictionary *dir_attrs = @{
      NSFilePosixPermissions : @(0700),
      NSFileProtectionKey : NSFileProtectionCompleteUntilFirstUserAuthentication,
    };
    if (![fm createDirectoryAtURL:dir
        withIntermediateDirectories:YES
                         attributes:dir_attrs
                              error:&err]) {
      os_log_error(dp_log(), "failed to create app storage directory");
      return -1;
    }
    (void)[dir setResourceValue:@YES forKey:NSURLIsExcludedFromBackupKey error:nil];

    NSURL *vault_url = [dir URLByAppendingPathComponent:@"vault.dp" isDirectory:NO];
    const char *utf8 = vault_url.path.UTF8String;
    if (!utf8) return -1;
    size_t len = strlen(utf8);
    if (len == 0 || (int64_t)len > cap) return -1;
    memcpy(buf, utf8, len);
    return (int64_t)len;
  }
}

int64_t droppass_platform_read_key_bundle(uint8_t *buf, int64_t cap,
                                          uint8_t *err_buf, int64_t err_cap) {
  if (!buf || cap < DROPPASS_KEY_BUNDLE_BYTES) return -1;
  char msg[512];
  msg[0] = '\0';
  int rc = droppass_ios_keychain_read_or_create_bundle(buf, (size_t)DROPPASS_KEY_BUNDLE_BYTES,
                                                       msg, sizeof(msg));
  if (rc == DROPPASS_KEY_BUNDLE_BYTES) {
    return (int64_t)DROPPASS_KEY_BUNDLE_BYTES;
  }
  if (err_buf && err_cap > 0 && msg[0] != '\0') {
    size_t len = strnlen(msg, (size_t)err_cap);
    memcpy(err_buf, msg, len);
    return -((int64_t)len);
  }
  return -1;
}

int32_t droppass_platform_auth_check(void) {
  return droppass_ios_auth_evaluate("用于验证身份以解锁 DropPass 密钥库或批准授权请求");
}

int32_t droppass_platform_register_push(void) {
  dispatch_block_t request_block = ^{
    UNUserNotificationCenter *center = [UNUserNotificationCenter currentNotificationCenter];
    UNAuthorizationOptions opts = UNAuthorizationOptionAlert | UNAuthorizationOptionBadge |
                                  UNAuthorizationOptionSound;
    [center requestAuthorizationWithOptions:opts
                          completionHandler:^(BOOL granted, NSError *error) {
                            (void)error;
                            if (granted) {
                              dispatch_async(dispatch_get_main_queue(), ^{
                                [UIApplication.sharedApplication registerForRemoteNotifications];
                              });
                            }
                          }];
  };
  if ([NSThread isMainThread]) {
    request_block();
  } else {
    dispatch_async(dispatch_get_main_queue(), request_block);
  }
  return 1;
}

int64_t droppass_platform_take_pending_oauth_url(uint8_t *buf, int64_t cap) {
  if (!buf || cap <= 0) return 0;
  @autoreleasepool {
    os_unfair_lock_lock(&g_oauth_lock);
    NSString *url = g_pending_oauth_url;
    g_pending_oauth_url = nil;
    os_unfair_lock_unlock(&g_oauth_lock);
    if (!url.length) return 0;
    const char *utf8 = url.UTF8String;
    if (!utf8) return 0;
    size_t len = strlen(utf8);
    if ((int64_t)len > cap) return 0;
    memcpy(buf, utf8, len);
    return (int64_t)len;
  }
}

void droppass_platform_log_error(const uint8_t *msg, int64_t msg_len) {
  if (!msg || msg_len <= 0) return;
  @autoreleasepool {
    size_t len = (size_t)(msg_len > 1024 ? 1024 : msg_len);
    NSString *s = [[NSString alloc] initWithBytes:msg length:len encoding:NSUTF8StringEncoding];
    if (s) {
      os_log_error(dp_log(), "%{public}@", s);
    }
  }
}
