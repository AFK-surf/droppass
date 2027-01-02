#include <android/log.h>
#include <jni.h>
#include <stdint.h>
#include <string.h>

#define DROPPASS_KEY_BUNDLE_BYTES 96

static JavaVM *g_jvm = NULL;
static jclass g_bridge_cls = NULL;
static jmethodID m_storage_path = NULL;
static jmethodID m_read_key_bundle = NULL;
static jmethodID m_auth_check = NULL;
static jmethodID m_register_push = NULL;
static jmethodID m_take_pending_oauth_url = NULL;
static jmethodID m_log_error = NULL;

static JNIEnv *dp_attach_env(int *did_attach) {
  *did_attach = 0;
  if (!g_jvm) return NULL;
  JNIEnv *env = NULL;
  jint rc = (*g_jvm)->GetEnv(g_jvm, (void **)&env, JNI_VERSION_1_6);
  if (rc == JNI_OK) return env;
  if (rc == JNI_EDETACHED) {
    if ((*g_jvm)->AttachCurrentThread(g_jvm, &env, NULL) == JNI_OK) {
      *did_attach = 1;
      return env;
    }
  }
  return NULL;
}

static void dp_detach_env(int did_attach) {
  if (did_attach && g_jvm) {
    (*g_jvm)->DetachCurrentThread(g_jvm);
  }
}

static int64_t dp_copy_jstring_utf8(JNIEnv *env, jstring jstr, uint8_t *buf, int64_t cap) {
  if (!jstr || !buf || cap <= 0) return 0;
  const char *utf = (*env)->GetStringUTFChars(env, jstr, NULL);
  if (!utf) return 0;
  size_t len = strlen(utf);
  int64_t out = 0;
  if (len > 0 && (int64_t)len <= cap) {
    memcpy(buf, utf, len);
    out = (int64_t)len;
  }
  (*env)->ReleaseStringUTFChars(env, jstr, utf);
  return out;
}

static int64_t dp_take_exception_utf8(JNIEnv *env, uint8_t *err_buf, int64_t err_cap) {
  jthrowable ex = (*env)->ExceptionOccurred(env);
  if (!ex) return -1;
  (*env)->ExceptionClear(env);
  if (!err_buf || err_cap <= 0) {
    (*env)->DeleteLocalRef(env, ex);
    return -1;
  }
  jclass ex_cls = (*env)->GetObjectClass(env, ex);
  jmethodID m_msg = (*env)->GetMethodID(env, ex_cls, "getMessage", "()Ljava/lang/String;");
  jstring msg = m_msg ? (jstring)(*env)->CallObjectMethod(env, ex, m_msg) : NULL;
  int64_t len = 0;
  if (msg) {
    len = dp_copy_jstring_utf8(env, msg, err_buf, err_cap);
    (*env)->DeleteLocalRef(env, msg);
  }
  (*env)->DeleteLocalRef(env, ex_cls);
  (*env)->DeleteLocalRef(env, ex);
  return len > 0 ? -len : -1;
}

JNIEXPORT void JNICALL Java_ai_droppass_mobile_DropPassBridge_nativeInit(JNIEnv *env, jclass cls) {
  if (!g_jvm) {
    (*env)->GetJavaVM(env, &g_jvm);
  }
  if (!g_bridge_cls) {
    g_bridge_cls = (jclass)(*env)->NewGlobalRef(env, cls);
    m_storage_path = (*env)->GetStaticMethodID(env, g_bridge_cls, "storagePath", "()Ljava/lang/String;");
    m_read_key_bundle = (*env)->GetStaticMethodID(env, g_bridge_cls, "readOrCreateKeyBundle", "()[B");
    m_auth_check = (*env)->GetStaticMethodID(env, g_bridge_cls, "authCheck", "()Z");
    m_register_push = (*env)->GetStaticMethodID(env, g_bridge_cls, "registerPush", "()Z");
    m_take_pending_oauth_url = (*env)->GetStaticMethodID(env, g_bridge_cls, "takePendingOAuthUrl", "()Ljava/lang/String;");
    m_log_error = (*env)->GetStaticMethodID(env, g_bridge_cls, "logError", "(Ljava/lang/String;)V");
  }
}

int64_t droppass_platform_storage_path(uint8_t *buf, int64_t cap) {
  if (!buf || cap <= 0 || !g_bridge_cls || !m_storage_path) return -1;
  int did_attach = 0;
  JNIEnv *env = dp_attach_env(&did_attach);
  if (!env) return -1;
  jstring res = (jstring)(*env)->CallStaticObjectMethod(env, g_bridge_cls, m_storage_path);
  int64_t out = -1;
  if ((*env)->ExceptionCheck(env)) {
    (*env)->ExceptionClear(env);
  } else if (res) {
    out = dp_copy_jstring_utf8(env, res, buf, cap);
    (*env)->DeleteLocalRef(env, res);
  }
  dp_detach_env(did_attach);
  return out;
}

int64_t droppass_platform_read_key_bundle(uint8_t *buf, int64_t cap,
                                          uint8_t *err_buf, int64_t err_cap) {
  if (!buf || cap < DROPPASS_KEY_BUNDLE_BYTES || !g_bridge_cls || !m_read_key_bundle) return -1;
  int did_attach = 0;
  JNIEnv *env = dp_attach_env(&did_attach);
  if (!env) return -1;
  jbyteArray arr = (jbyteArray)(*env)->CallStaticObjectMethod(env, g_bridge_cls, m_read_key_bundle);
  int64_t out = -1;
  if ((*env)->ExceptionCheck(env)) {
    out = dp_take_exception_utf8(env, err_buf, err_cap);
  } else if (arr) {
    jsize len = (*env)->GetArrayLength(env, arr);
    if (len == DROPPASS_KEY_BUNDLE_BYTES) {
      (*env)->GetByteArrayRegion(env, arr, 0, DROPPASS_KEY_BUNDLE_BYTES, (jbyte *)buf);
      out = (int64_t)DROPPASS_KEY_BUNDLE_BYTES;
    }
    (*env)->DeleteLocalRef(env, arr);
  }
  dp_detach_env(did_attach);
  return out;
}

int32_t droppass_platform_auth_check(void) {
  if (!g_bridge_cls || !m_auth_check) return 0;
  int did_attach = 0;
  JNIEnv *env = dp_attach_env(&did_attach);
  if (!env) return 0;
  jboolean ok = (*env)->CallStaticBooleanMethod(env, g_bridge_cls, m_auth_check);
  if ((*env)->ExceptionCheck(env)) {
    (*env)->ExceptionClear(env);
    dp_detach_env(did_attach);
    return 0;
  }
  dp_detach_env(did_attach);
  return ok == JNI_TRUE ? 1 : 0;
}

int32_t droppass_platform_register_push(void) {
  if (!g_bridge_cls || !m_register_push) return 0;
  int did_attach = 0;
  JNIEnv *env = dp_attach_env(&did_attach);
  if (!env) return 0;
  jboolean ok = (*env)->CallStaticBooleanMethod(env, g_bridge_cls, m_register_push);
  if ((*env)->ExceptionCheck(env)) {
    (*env)->ExceptionClear(env);
    dp_detach_env(did_attach);
    return 0;
  }
  dp_detach_env(did_attach);
  return ok == JNI_TRUE ? 1 : 0;
}

int64_t droppass_platform_take_pending_oauth_url(uint8_t *buf, int64_t cap) {
  if (!buf || cap <= 0 || !g_bridge_cls || !m_take_pending_oauth_url) return 0;
  int did_attach = 0;
  JNIEnv *env = dp_attach_env(&did_attach);
  if (!env) return 0;
  jstring res = (jstring)(*env)->CallStaticObjectMethod(env, g_bridge_cls, m_take_pending_oauth_url);
  int64_t out = 0;
  if ((*env)->ExceptionCheck(env)) {
    (*env)->ExceptionClear(env);
  } else if (res) {
    out = dp_copy_jstring_utf8(env, res, buf, cap);
    (*env)->DeleteLocalRef(env, res);
  }
  dp_detach_env(did_attach);
  return out;
}

void droppass_platform_log_error(const uint8_t *msg, int64_t msg_len) {
  if (!msg || msg_len <= 0) return;
  char tmp[1025];
  size_t n = (size_t)(msg_len > 1024 ? 1024 : msg_len);
  memcpy(tmp, msg, n);
  tmp[n] = '\0';
  __android_log_print(ANDROID_LOG_ERROR, "DropPass", "%s", tmp);
}
