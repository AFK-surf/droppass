#!/usr/bin/env bash
# Build DropPass Android native library (libinvar_android.so = Invar host +
# DropPass JNI bridge + libdroppass_mobile_native.a + Pion runtime), compile Java
# host sources against Android SDK, and optionally assemble a signed debug APK.
#
# Usage:
#   build-android.sh --dry-run    Validate AndroidManifest.xml, Gradle files, and sources
#   build-android.sh              Build libdroppass_mobile_native.a, libinvar_android.so, and compile Java classes
#   build-android.sh --build-apk  Full native + Java + aapt2/d8/zipalign/apksigner debug APK assembly
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
PIONC="${PIONC:-pionc}"
PION_SRC="${PION_SRC:-}"
INVAR_DIR="${INVAR_DIR:-}"
OUT_DIR="${OUT_DIR:-$APP_DIR/out/android}"
LIB_DIR="$OUT_DIR/libs"
API_LEVEL="${ANDROID_API_LEVEL:-26}"
COMPILE_SDK="${ANDROID_COMPILE_SDK:-35}"
BUILD_APK=0
DRY_RUN=0

for arg in "$@"; do
  case "$arg" in
    --dry-run) DRY_RUN=1 ;;
    --build-apk) BUILD_APK=1 ;;
    *)
      echo "ERROR: Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

echo "DropPass Android build configuration:"
echo "  Application ID: ai.droppass.mobile"
echo "  minSdk / ABI  : $API_LEVEL / arm64-v8a"
echo "  compileSdk    : $COMPILE_SDK"
echo "  Manifest      : $SCRIPT_DIR/AndroidManifest.xml"

for needle in 'dev.invar.edge' 'android.permission.USE_BIOMETRIC' 'android.permission.POST_NOTIFICATIONS' 'enableOnBackInvokedCallback="true"' 'glEsVersion="0x00030000"' 'ai.droppass.mobile.MainActivity' 'droppass' 'auth' '/callback'; do
  grep -q "$needle" "$SCRIPT_DIR/AndroidManifest.xml" || {
    echo "ERROR: AndroidManifest.xml missing $needle" >&2
    exit 1
  }
done
for req in \
  settings.gradle.kts \
  build.gradle.kts \
  app/build.gradle.kts \
  app/src/main/cpp/CMakeLists.txt \
  app/src/main/cpp/droppass_android_bridge.c \
  app/src/main/java/ai/droppass/mobile/MainActivity.java \
  app/src/main/java/ai/droppass/mobile/DropPassBridge.java \
  app/src/main/java/ai/droppass/mobile/DropPassKeystore.java \
  app/src/main/java/ai/droppass/mobile/DropPassAuth.java; do
  if [ ! -f "$SCRIPT_DIR/$req" ]; then
    echo "ERROR: Missing Android host file: $SCRIPT_DIR/$req" >&2
    exit 1
  fi
done

if [ "$DRY_RUN" -eq 1 ]; then
  echo "Dry-run checked AndroidManifest.xml, Gradle configuration, JNI C, and Java host sources (no binary built)."
  exit 0
fi

if ! command -v "$PIONC" >/dev/null 2>&1; then
  echo "ERROR: pionc compiler not found ($PIONC)." >&2
  exit 1
fi
if [ -z "$INVAR_DIR" ] || [ ! -d "$INVAR_DIR/packages/host/native" ] || [ ! -d "$INVAR_DIR/android/app/src/main/java/dev/invar" ]; then
  echo "ERROR: INVAR_DIR must point to pinned invar@d3cf3d58 checkout." >&2
  exit 1
fi
if [ -z "$PION_SRC" ]; then
  PIONC_DIR="$(cd "$(dirname "$(command -v "$PIONC")")" && pwd)"
  if [ -d "$PIONC_DIR/../runtime" ]; then
    PION_SRC="$(cd "$PIONC_DIR/.." && pwd)"
  elif [ -d "$PIONC_DIR/../share/pion/runtime" ]; then
    PION_SRC="$(cd "$PIONC_DIR/../share/pion" && pwd)"
  fi
fi
if [ -z "$PION_SRC" ] || [ ! -f "$PION_SRC/runtime/pion_rt.c" ]; then
  echo "ERROR: PION_SRC must point to a pion checkout containing runtime/pion_rt.c." >&2
  exit 1
fi

SDK_ROOT="${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Library/Android/sdk}}"
NDK_DIR="${ANDROID_NDK_HOME:-}"
if [ -z "$NDK_DIR" ] && [ -d "$SDK_ROOT/ndk" ]; then
  NDK_DIR="$(ls -d "$SDK_ROOT"/ndk/* 2>/dev/null | sort -V | tail -n 1 || true)"
fi
if [ -z "$NDK_DIR" ] || [ ! -d "$NDK_DIR/toolchains/llvm/prebuilt" ]; then
  echo "ERROR: Android NDK not found (set ANDROID_NDK_HOME or install under $SDK_ROOT/ndk)." >&2
  exit 1
fi
HOST_TAG="$(if [ "$(uname)" = "Darwin" ]; then echo darwin-x86_64; else echo linux-x86_64; fi)"
NDK_BIN="$NDK_DIR/toolchains/llvm/prebuilt/$HOST_TAG/bin"
NDK_CC="$NDK_BIN/aarch64-linux-android${API_LEVEL}-clang"
if [ ! -x "$NDK_CC" ]; then
  echo "ERROR: Missing NDK clang: $NDK_CC" >&2
  exit 1
fi

mkdir -p "$LIB_DIR"

echo "==> [1/4] Type-checking apps/mobile/native"
"$PIONC" check "$APP_DIR/native"

echo "==> [2/4] Building libdroppass_mobile_native.a (android_arm64, --entry-symbol invar_main)"
APP_LIB="$LIB_DIR/libdroppass_mobile_native.a"
rm -f "$APP_LIB"
"$PIONC" build --release --target android_arm64 --entry-symbol invar_main --emit-staticlib "$APP_LIB" "$APP_DIR/native"
if [ ! -s "$APP_LIB" ]; then
  echo "ERROR: Expected non-empty static library at $APP_LIB" >&2
  exit 1
fi

echo "==> [3/4] Building Pion runtime + libinvar_android.so (arm64-v8a, API $API_LEVEL)"
RT_OBJ="$LIB_DIR/pion_rt.o"
RT_IO_OBJ="$LIB_DIR/pion_io.o"
RT_MATH_OBJ="$LIB_DIR/pion_math.o"
RT_BUDGET_OBJ="$LIB_DIR/pion_budget_stub.o"
"$NDK_CC" -O2 -fPIC -DPION_RT_CORE_ONLY -I"$PION_SRC/runtime" -c "$PION_SRC/runtime/pion_rt.c" -o "$RT_OBJ"
"$NDK_CC" -O2 -fPIC -DPION_RT_IO_ONLY -I"$PION_SRC/runtime" -c "$PION_SRC/runtime/pion_rt.c" -o "$RT_IO_OBJ"
"$NDK_CC" -O2 -fPIC -I"$PION_SRC/runtime" -c "$PION_SRC/runtime/pion_math.c" -o "$RT_MATH_OBJ"
"$NDK_CC" -O2 -fPIC -I"$PION_SRC/runtime" -c "$PION_SRC/runtime/pion_budget_stub.c" -o "$RT_BUDGET_OBJ"

SO_OUT="$OUT_DIR/jniLibs/arm64-v8a/libinvar_android.so"
mkdir -p "$(dirname "$SO_OUT")"
# libdroppass_mobile_native.a already bundles Invar's android_host.c, film_none.c,
# pion_mb_compat.c, and wake_bridge.c; wrap it in --whole-archive so JNI_OnLoad
# and Java_dev_invar_* exports are retained in libinvar_android.so.
"$NDK_CC" -O2 -shared -fPIC -ffp-contract=off \
  -I"$INVAR_DIR/packages/host/compat" \
  -I"$INVAR_DIR/packages/host/native" \
  -Wl,-Bsymbolic -Wl,--no-undefined -Wl,-z,max-page-size=16384 \
  -Wl,-soname,libinvar_android.so \
  "$SCRIPT_DIR/app/src/main/cpp/droppass_android_bridge.c" \
  "$RT_OBJ" "$RT_IO_OBJ" "$RT_MATH_OBJ" "$RT_BUDGET_OBJ" \
  -Wl,--whole-archive "$APP_LIB" -Wl,--no-whole-archive \
  -lGLESv3 -lEGL -landroid -llog -lz -lm \
  -o "$SO_OUT"

if [ ! -s "$SO_OUT" ]; then
  echo "ERROR: Expected non-empty shared library at $SO_OUT" >&2
  exit 1
fi
NDK_NM="$NDK_BIN/llvm-nm"
NDK_READELF="$NDK_BIN/llvm-readelf"
SO_SYMS="$("$NDK_NM" -D --defined-only "$SO_OUT")"
for sym in JNI_OnLoad Java_dev_invar_Native_start Java_ai_droppass_mobile_DropPassBridge_nativeInit invar_main mb_host_run droppass_platform_storage_path droppass_platform_read_key_bundle droppass_platform_auth_check droppass_platform_register_push droppass_platform_take_pending_oauth_url droppass_platform_log_error; do
  grep -q " T ${sym}$" <<< "$SO_SYMS" || {
    echo "ERROR: Missing expected exported symbol $sym in $SO_OUT" >&2
    exit 1
  }
done
if [ -x "$NDK_READELF" ]; then
  "$NDK_READELF" -lW "$SO_OUT" | awk '$1 == "LOAD" { n++; if ($NF != "0x4000") bad = 1 } END { exit !n || bad }' || {
    echo "ERROR: $SO_OUT LOAD segments are not aligned to 16 KB (0x4000) pages" >&2
    exit 1
  }
fi
echo "Built $SO_OUT ($(wc -c < "$SO_OUT" | tr -d ' ') bytes, 16 KB page-aligned)"

echo "==> [4/4] Compiling DropPass Android Java host sources"
ANDROID_JAR="$SDK_ROOT/platforms/android-${COMPILE_SDK}/android.jar"
if [ ! -f "$ANDROID_JAR" ]; then
  echo "ERROR: Missing Android SDK platform jar: $ANDROID_JAR" >&2
  exit 1
fi
JAVAC_BIN="${JAVA_HOME:+$JAVA_HOME/bin/}javac"
if ! command -v "$JAVAC_BIN" >/dev/null 2>&1; then
  JAVAC_BIN="$(command -v javac || true)"
fi
if [ -z "$JAVAC_BIN" ]; then
  echo "ERROR: javac not found (set JAVA_HOME to JDK 17+)." >&2
  exit 1
fi

BUILD_TOOLS_DIR="$(ls -d "$SDK_ROOT"/build-tools/* 2>/dev/null | sort -V | tail -n 1 || true)"
APK_WORK="$OUT_DIR/apk"
GEN_DIR="$OUT_DIR/gen"
rm -rf "$GEN_DIR" "$APK_WORK"
mkdir -p "$GEN_DIR" "$APK_WORK/dex" "$APK_WORK/lib/arm64-v8a"

# Generate dev.invar.R and compiled resources from Invar's Android res directory.
INVAR_RES_DIR="$INVAR_DIR/android/app/src/main/res"
if [ -n "$BUILD_TOOLS_DIR" ] && [ -x "$BUILD_TOOLS_DIR/aapt2" ] && [ -d "$INVAR_RES_DIR" ]; then
  AAPT2="$BUILD_TOOLS_DIR/aapt2"
  "$AAPT2" compile --dir "$INVAR_RES_DIR" -o "$APK_WORK/invar-res.zip"
  "$AAPT2" link \
    -o "$APK_WORK/base.apk" \
    -I "$ANDROID_JAR" \
    --manifest "$SCRIPT_DIR/AndroidManifest.xml" \
    --min-sdk-version "$API_LEVEL" \
    --target-sdk-version "$COMPILE_SDK" \
    --version-code 1 \
    --version-name "0.1.0" \
    --extra-packages dev.invar \
    --java "$GEN_DIR" \
    "$APK_WORK/invar-res.zip"
else
  mkdir -p "$GEN_DIR/dev/invar"
  cat > "$GEN_DIR/dev/invar/R.java" <<'EOF'
package dev.invar;
public final class R {
    public static final class drawable { public static final int ic_notification = 0x7f010001; }
    public static final class color { public static final int invar_notice = 0x7f020001; }
}
EOF
fi

CLS_DIR="$OUT_DIR/classes"
rm -rf "$CLS_DIR"
mkdir -p "$CLS_DIR"
JAVA_FILES=()
while IFS= read -r f; do
  JAVA_FILES+=("$f")
done < <(find \
  "$SCRIPT_DIR/app/src/main/java" \
  "$GEN_DIR" \
  "$INVAR_DIR/android/app/src/main/java/dev/invar" \
  "$INVAR_DIR/android/jzlib/src" \
  -name '*.java' | sort)

# Compile DropPass Java sources + Invar's pure-JDK/SDK classes (excluding AndroidX/Media3 optional views when jars are absent).
COMPILE_CP="$ANDROID_JAR"
EXTRA_JARS=()
if [ -n "${INVAR_ANDROID_JARS_DIR:-}" ] && [ -d "$INVAR_ANDROID_JARS_DIR" ]; then
  for j in "$INVAR_ANDROID_JARS_DIR"/*.jar; do
    if [ -f "$j" ]; then
      COMPILE_CP="$COMPILE_CP:$j"
      EXTRA_JARS+=("$j")
    fi
  done
  "$JAVAC_BIN" -proc:none -source 17 -target 17 -cp "$COMPILE_CP" -d "$CLS_DIR" "${JAVA_FILES[@]}"
else
  # Compile DropPass Java sources against android.jar + Invar core public host API stubs/sources.
  FILTERED_FILES=()
  for f in "${JAVA_FILES[@]}"; do
    case "$f" in
      */NativeViews.java|*/BrowserViews.java|*/StreamView.java|*/CameraView.java|*/Player*.java|*/Folds.java|*/SizeClass.java|*/Autofills.java)
        ;;
      *)
        FILTERED_FILES+=("$f")
        ;;
    esac
  done
  echo "Note: INVAR_ANDROID_JARS_DIR not set; compiling DropPass host + Invar core classes without optional AndroidX/Media3 view wrappers."
  "$JAVAC_BIN" -proc:none -source 17 -target 17 -cp "$COMPILE_CP" -d "$CLS_DIR" "${FILTERED_FILES[@]}"
fi

if [ "$BUILD_APK" -eq 0 ]; then
  echo "Android native library (libinvar_android.so) and Java host sources built cleanly."
  echo "Pass --build-apk (with INVAR_ANDROID_JARS_DIR set) to assemble and sign DropPass-debug.apk."
  exit 0
fi

if [ -z "$BUILD_TOOLS_DIR" ]; then
  echo "ERROR: Android SDK build-tools not found under $SDK_ROOT/build-tools." >&2
  exit 1
fi
if [ ! -f "$APK_WORK/base.apk" ]; then
  echo "ERROR: aapt2 base.apk was not generated." >&2
  exit 1
fi
D8="$BUILD_TOOLS_DIR/d8"
ZIPALIGN="$BUILD_TOOLS_DIR/zipalign"
APKSIGNER="$BUILD_TOOLS_DIR/apksigner"

cp "$SO_OUT" "$APK_WORK/lib/arm64-v8a/libinvar_android.so"

CLASS_JARS=()
while IFS= read -r cf; do
  CLASS_JARS+=("$cf")
done < <(find "$CLS_DIR" -name '*.class' | sort)
"$D8" --min-api "$API_LEVEL" --lib "$ANDROID_JAR" --output "$APK_WORK/dex" "${CLASS_JARS[@]}" "${EXTRA_JARS[@]}"

cp "$APK_WORK/base.apk" "$APK_WORK/unsigned.apk"
(cd "$APK_WORK/dex" && zip -Xq "$APK_WORK/unsigned.apk" classes*.dex)
(cd "$APK_WORK" && zip -Xq "$APK_WORK/unsigned.apk" lib/arm64-v8a/libinvar_android.so)
"$ZIPALIGN" -f -p 4 "$APK_WORK/unsigned.apk" "$APK_WORK/aligned.apk"

DEBUG_KS="$APK_WORK/debug.keystore"
KEYTOOL_BIN="${JAVA_HOME:+$JAVA_HOME/bin/}keytool"
if ! command -v "$KEYTOOL_BIN" >/dev/null 2>&1; then
  KEYTOOL_BIN="$(command -v keytool)"
fi
"$KEYTOOL_BIN" -genkeypair -v -keystore "$DEBUG_KS" -storepass android -alias androiddebugkey \
  -keypass android -keyalg RSA -keysize 2048 -validity 10000 \
  -dname "CN=Android Debug,O=Android,C=US" >/dev/null 2>&1

FINAL_APK="$OUT_DIR/DropPass-debug.apk"
"$APKSIGNER" sign --ks "$DEBUG_KS" --ks-pass pass:android --key-pass pass:android \
  --out "$FINAL_APK" "$APK_WORK/aligned.apk"
"$APKSIGNER" verify "$FINAL_APK"
echo "Built and signed debug APK: $FINAL_APK ($(wc -c < "$FINAL_APK" | tr -d ' ') bytes)"
