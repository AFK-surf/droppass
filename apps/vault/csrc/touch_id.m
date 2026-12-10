#import <LocalAuthentication/LocalAuthentication.h>
#include <string.h>
#include <CoreFoundation/CoreFoundation.h>
#include <Security/Security.h>

static CFMutableDictionaryRef item_query(const char *vault_id) {
    CFMutableDictionaryRef query = CFDictionaryCreateMutable(kCFAllocatorDefault, 0,
        &kCFTypeDictionaryKeyCallBacks, &kCFTypeDictionaryValueCallBacks);
    CFStringRef account = CFStringCreateWithCString(kCFAllocatorDefault, vault_id, kCFStringEncodingUTF8);
    if (!query || !account) {
        if (query) CFRelease(query);
        if (account) CFRelease(account);
        return NULL;
    }
    CFDictionarySetValue(query, kSecClass, kSecClassGenericPassword);
    CFDictionarySetValue(query, kSecAttrService, CFSTR("ai.droppass.vault-unlock"));
    CFDictionarySetValue(query, kSecAttrAccount, account);
    CFDictionarySetValue(query, kSecUseDataProtectionKeychain, kCFBooleanTrue);
    CFRelease(account);
    return query;
}

int droppass_touch_capable(void) {
    LAContext *context = [[LAContext alloc] init];
    return [context canEvaluatePolicy:LAPolicyDeviceOwnerAuthenticationWithBiometrics error:NULL] &&
        context.biometryType == LABiometryTypeTouchID;
}

int droppass_touch_available(const char *vault_id) {
    if (!droppass_touch_capable()) return 0;
    CFMutableDictionaryRef query = item_query(vault_id);
    if (!query) return 0;
    LAContext *context = [[LAContext alloc] init];
    context.interactionNotAllowed = YES;
    CFDictionarySetValue(query, kSecUseAuthenticationContext, (__bridge CFTypeRef)context);
    CFDictionarySetValue(query, kSecReturnAttributes, kCFBooleanTrue);
    OSStatus status = SecItemCopyMatching(query, NULL);
    CFRelease(query);
    return status == errSecSuccess || status == errSecInteractionNotAllowed;
}

int droppass_touch_save(const char *vault_id, const unsigned char *keys, int length) {
    if (!droppass_touch_capable()) return 0;
    CFMutableDictionaryRef item = item_query(vault_id);
    if (!item) return 0;
    SecAccessControlRef control = SecAccessControlCreateWithFlags(kCFAllocatorDefault,
        kSecAttrAccessibleWhenUnlockedThisDeviceOnly, kSecAccessControlBiometryCurrentSet, NULL);
    // Copy into Keychain's argument without allocating a second plaintext buffer.
    CFDataRef data = CFDataCreateWithBytesNoCopy(kCFAllocatorDefault, keys, length, kCFAllocatorNull);
    OSStatus status = errSecParam;
    if (control && data) status = SecItemDelete(item);
    if (status == errSecSuccess || status == errSecItemNotFound) {
        CFDictionarySetValue(item, kSecAttrAccessControl, control);
        CFDictionarySetValue(item, kSecValueData, data);
        status = SecItemAdd(item, NULL);
    }
    if (data) CFRelease(data);
    if (control) CFRelease(control);
    CFRelease(item);
    return status == errSecSuccess;
}

void droppass_touch_forget(const char *vault_id) {
    CFMutableDictionaryRef query = item_query(vault_id);
    if (!query) return;
    SecItemDelete(query);
    CFRelease(query);
}

int droppass_touch_read(const char *vault_id, unsigned char *output, int length) {
    if (!droppass_touch_capable()) return 0;
    CFMutableDictionaryRef query = item_query(vault_id);
    if (!query) return 0;
    LAContext *context = [[LAContext alloc] init];
    context.localizedReason = @"Unlock your droppass vault";
    CFDictionarySetValue(query, kSecUseAuthenticationContext, (__bridge CFTypeRef)context);
    CFDictionarySetValue(query, kSecReturnData, kCFBooleanTrue);
    CFTypeRef result = NULL;
    OSStatus status = SecItemCopyMatching(query, &result);
    CFRelease(query);
    int ok = status == errSecSuccess && result &&
        CFGetTypeID(result) == CFDataGetTypeID() && CFDataGetLength(result) == length;
    if (ok) memcpy(output, CFDataGetBytePtr(result), (size_t)length);
    if (result) CFRelease(result);
    return ok;
}
