#import "DropPassAuth.h"

#import <Foundation/Foundation.h>
#import <LocalAuthentication/LocalAuthentication.h>
#include <stdatomic.h>

static const NSTimeInterval kDropPassAuthTimeoutSec = 60.0;

int droppass_ios_auth_evaluate(const char *reason_utf8) {
  @autoreleasepool {
    LAContext *context = [[LAContext alloc] init];
    NSError *can_error = nil;
    LAPolicy policy = LAPolicyDeviceOwnerAuthenticationWithBiometrics;
    if (![context canEvaluatePolicy:policy error:&can_error]) {
      can_error = nil;
      policy = LAPolicyDeviceOwnerAuthentication;
      if (![context canEvaluatePolicy:policy error:&can_error]) {
        return 0;
      }
    }

    NSString *reason = reason_utf8 && reason_utf8[0] != '\0'
                           ? [NSString stringWithUTF8String:reason_utf8]
                           : @"用于验证身份以解锁密钥库或批准授权请求";
    if (!reason) {
      reason = @"用于验证身份以解锁密钥库或批准授权请求";
    }

    __block _Atomic int done = 0;
    __block _Atomic int passed = 0;
    dispatch_semaphore_t sem = [NSThread isMainThread] ? nil : dispatch_semaphore_create(0);

    [context evaluatePolicy:policy
            localizedReason:reason
                      reply:^(BOOL success, NSError *reply_error) {
                        atomic_store_explicit(&passed, (success && reply_error == nil) ? 1 : 0,
                                              memory_order_release);
                        atomic_store_explicit(&done, 1, memory_order_release);
                        if (sem) {
                          dispatch_semaphore_signal(sem);
                        }
                      }];

    if ([NSThread isMainThread]) {
      NSDate *deadline = [NSDate dateWithTimeIntervalSinceNow:kDropPassAuthTimeoutSec];
      while (!atomic_load_explicit(&done, memory_order_acquire) &&
             [deadline timeIntervalSinceNow] > 0) {
        [[NSRunLoop currentRunLoop] runMode:NSDefaultRunLoopMode
                                 beforeDate:[NSDate dateWithTimeIntervalSinceNow:0.01]];
      }
    } else {
      dispatch_time_t timeout =
          dispatch_time(DISPATCH_TIME_NOW, (int64_t)(kDropPassAuthTimeoutSec * NSEC_PER_SEC));
      (void)dispatch_semaphore_wait(sem, timeout);
    }

    if (!atomic_load_explicit(&done, memory_order_acquire)) {
      [context invalidate];
      return 0;
    }
    return atomic_load_explicit(&passed, memory_order_acquire);
  }
}
