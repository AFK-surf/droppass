#!/usr/bin/env bash
# Build DropPass Android native library (libinvar_android.so = Invar host +
# DropPass JNI bridge + libdroppass_mobile_native.a + Pion runtime), compile Java
# host sources against Android SDK and resolved transitive AndroidX/Kotlin
# runtime dependencies, and optionally assemble a signed debug APK.
#
# Usage:
#   build-android.sh --dry-run    Validate AndroidManifest.xml, Gradle files, and sources
#   build-android.sh              Build libdroppass_mobile_native.a, libinvar_android.so, and compile Java classes
#   build-android.sh --build-apk  Full native + Java + transitive deps + aapt2/d8/zipalign/apksigner debug APK assembly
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

for needle in 'dev.invar.edge' 'android.permission.ACCESS_NETWORK_STATE' 'android.permission.USE_BIOMETRIC' 'android.permission.POST_NOTIFICATIONS' 'enableOnBackInvokedCallback="true"' 'glEsVersion="0x00030000"' 'ai.droppass.mobile.MainActivity' 'android:launchMode="singleTask"' 'android:documentLaunchMode="never"' 'droppass' 'auth' '/callback'; do
  grep -q "$needle" "$SCRIPT_DIR/AndroidManifest.xml" || {
    echo "ERROR: AndroidManifest.xml missing $needle" >&2
    exit 1
  }
done
for req in \
  settings.gradle.kts \
  build.gradle.kts \
  gradle.properties \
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
grep -q '^android.useAndroidX=true$' "$SCRIPT_DIR/gradle.properties" || {
  echo "ERROR: gradle.properties missing android.useAndroidX=true" >&2
  exit 1
}
for dep in \
  'androidx.core:core:' \
  'androidx.media3:media3-common:' \
  'androidx.media3:media3-datasource:' \
  'androidx.media3:media3-exoplayer:' \
  'androidx.media3:media3-extractor:' \
  'androidx.webkit:webkit:' \
  'androidx.window:window:' \
  'androidx.window:window-core:' \
  'androidx.window:window-java:' \
  'org.jetbrains.kotlin:kotlin-stdlib:' \
  'org.jetbrains.kotlinx:kotlinx-coroutines-android:' \
  'exportDebugRuntimeDeps'; do
  grep -qF "$dep" "$SCRIPT_DIR/app/build.gradle.kts" || {
    echo "ERROR: app/build.gradle.kts missing required runtime entry: $dep" >&2
    exit 1
  }
done

if [ "$DRY_RUN" -eq 1 ]; then
  echo "Dry-run checked AndroidManifest.xml, Gradle configuration, runtime dependencies, JNI C, and Java host sources (no binary built)."
  exit 0
fi

find_java_home() {
  if [ -n "${JAVA_HOME:-}" ] && [ -x "$JAVA_HOME/bin/javac" ]; then
    echo "$JAVA_HOME"
    return 0
  fi
  for cand in \
    /opt/homebrew/opt/openjdk@17 \
    /opt/homebrew/opt/openjdk@21 \
    /usr/local/opt/openjdk@17 \
    /usr/local/opt/openjdk@21; do
    if [ -x "$cand/bin/javac" ]; then
      echo "$cand"
      return 0
    fi
  done
  if [ -x /usr/libexec/java_home ]; then
    for ver in 17 21; do
      local jh
      jh="$(/usr/libexec/java_home -v "$ver" 2>/dev/null || true)"
      if [ -n "$jh" ] && [ -x "$jh/bin/javac" ]; then
        echo "$jh"
        return 0
      fi
    done
    local jh
    jh="$(/usr/libexec/java_home 2>/dev/null || true)"
    if [ -n "$jh" ] && [ -x "$jh/bin/javac" ]; then
      echo "$jh"
      return 0
    fi
  fi
  local jc
  jc="$(command -v javac 2>/dev/null || true)"
  if [ -n "$jc" ]; then
    cd "$(dirname "$jc")/.." && pwd
    return 0
  fi
  return 1
}

find_gradle() {
  if [ -n "${GRADLE:-}" ] && [ -x "$GRADLE" ]; then
    echo "$GRADLE"
    return 0
  fi
  if [ -x "$SCRIPT_DIR/gradlew" ]; then
    echo "$SCRIPT_DIR/gradlew"
    return 0
  fi
  if command -v gradle >/dev/null 2>&1; then
    command -v gradle
    return 0
  fi
  local cached
  cached="$(ls -d "$HOME"/.gradle/wrapper/dists/gradle-8.*/*/gradle-*/bin/gradle 2>/dev/null | sort -V | tail -n 1 || true)"
  if [ -n "$cached" ] && [ -x "$cached" ]; then
    echo "$cached"
    return 0
  fi
  cached="$(ls -d "$HOME"/.gradle/wrapper/dists/gradle-*/*/gradle-*/bin/gradle 2>/dev/null | sort -V | tail -n 1 || true)"
  if [ -n "$cached" ] && [ -x "$cached" ]; then
    echo "$cached"
    return 0
  fi
  return 1
}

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

JAVA_HOME_RESOLVED="$(find_java_home || true)"
if [ -z "$JAVA_HOME_RESOLVED" ]; then
  echo "ERROR: javac not found (set JAVA_HOME to JDK 17+)." >&2
  exit 1
fi
export JAVA_HOME="$JAVA_HOME_RESOLVED"
export ANDROID_HOME="$SDK_ROOT"
JAVAC_BIN="$JAVA_HOME/bin/javac"
JAR_BIN="$JAVA_HOME/bin/jar"
KEYTOOL_BIN="$JAVA_HOME/bin/keytool"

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

echo "==> [4/4] Resolving runtime dependencies and compiling DropPass Android Java host sources"
ANDROID_JAR="$SDK_ROOT/platforms/android-${COMPILE_SDK}/android.jar"
if [ ! -f "$ANDROID_JAR" ]; then
  echo "ERROR: Missing Android SDK platform jar: $ANDROID_JAR" >&2
  exit 1
fi
if ! command -v python3 >/dev/null 2>&1; then
  echo "ERROR: python3 is required to unpack AAR dependencies and verify DEX completeness." >&2
  exit 1
fi

BUILD_TOOLS_DIR="$(ls -d "$SDK_ROOT"/build-tools/* 2>/dev/null | sort -V | tail -n 1 || true)"
APK_WORK="$OUT_DIR/apk"
GEN_DIR="$OUT_DIR/gen"
DEPS_DIR="$APK_WORK/deps"
DEPS_JARS_DIR="$DEPS_DIR/jars"
DEPS_RES_DIR="$DEPS_DIR/res"
META_INF_DIR="$APK_WORK/meta-inf"
rm -rf "$GEN_DIR" "$APK_WORK"
mkdir -p "$GEN_DIR" "$APK_WORK/dex" "$APK_WORK/lib/arm64-v8a" "$DEPS_JARS_DIR" "$DEPS_RES_DIR" "$META_INF_DIR"

# Resolve full transitive runtime dependency list (JARs + AARs).
# Prefer explicit INVAR_ANDROID_JARS_DIR override; otherwise invoke Gradle's
# :app:exportDebugRuntimeDeps so app/build.gradle.kts remains the single source of truth.
DEPS_TSV="$DEPS_DIR/deps.tsv"
DEPS_RESOLVED=0
if [ -n "${INVAR_ANDROID_JARS_DIR:-}" ]; then
  if [ ! -d "$INVAR_ANDROID_JARS_DIR" ]; then
    echo "ERROR: INVAR_ANDROID_JARS_DIR does not exist: $INVAR_ANDROID_JARS_DIR" >&2
    exit 1
  fi
  python3 - "$INVAR_ANDROID_JARS_DIR" "$DEPS_TSV" <<'PY'
import os, sys
src_dir, out_tsv = sys.argv[1], sys.argv[2]
rows = []
for name in sorted(os.listdir(src_dir)):
    path = os.path.join(src_dir, name)
    if not os.path.isfile(path):
        continue
    low = name.lower()
    if low.endswith(".aar"):
        rows.append(f"aar\t{name}\t{os.path.abspath(path)}")
    elif low.endswith(".jar"):
        rows.append(f"jar\t{name}\t{os.path.abspath(path)}")
with open(out_tsv, "w", encoding="utf-8") as f:
    for r in rows:
        f.write(r + "\n")
PY
  DEPS_RESOLVED=1
  echo "Using runtime artifacts from INVAR_ANDROID_JARS_DIR=$INVAR_ANDROID_JARS_DIR ($(wc -l < "$DEPS_TSV" | tr -d ' ') entries)"
else
  GRADLE_BIN="$(find_gradle || true)"
  if [ -n "$GRADLE_BIN" ]; then
    echo "Resolving debugRuntimeClasspath via Gradle ($GRADLE_BIN)"
    (cd "$SCRIPT_DIR" && "$GRADLE_BIN" --no-daemon -PskipNativeBuild=true :app:exportDebugRuntimeDeps -PdepsOutFile="$DEPS_TSV")
    DEPS_RESOLVED=1
    echo "Resolved $(wc -l < "$DEPS_TSV" | tr -d ' ') transitive runtime artifacts from app/build.gradle.kts"
  elif [ "$BUILD_APK" -eq 1 ]; then
    echo "ERROR: --build-apk requires Gradle (to resolve debugRuntimeClasspath from app/build.gradle.kts) or INVAR_ANDROID_JARS_DIR containing the full runtime dependency JARs/AARs." >&2
    exit 1
  fi
fi

# Extract AAR classes.jar / libs/*.jar / res/ and merge META-INF/services/* from all runtime JARs.
EXTRA_JARS=()
AAR_RES_DIRS=()
EXTRA_R_PKGS="dev.invar"
if [ "$DEPS_RESOLVED" -eq 1 ]; then
  DEPS_JARS_LIST="$DEPS_DIR/jars.list"
  DEPS_RES_LIST="$DEPS_DIR/res.list"
  DEPS_PKGS_FILE="$DEPS_DIR/r_packages.txt"
  python3 - "$DEPS_TSV" "$DEPS_JARS_DIR" "$DEPS_RES_DIR" "$META_INF_DIR" "$DEPS_JARS_LIST" "$DEPS_RES_LIST" "$DEPS_PKGS_FILE" <<'PY'
import os, shutil, sys, xml.etree.ElementTree as ET, zipfile

deps_tsv, jars_dir, res_dir, meta_dir, jars_list, res_list, pkgs_file = sys.argv[1:8]
jar_paths = []
res_paths = []
r_pkgs = ["dev.invar"]
seen_pkgs = {"dev.invar"}
services = {}  # rel_path -> list of unique lines preserving order

def record_services(zf):
    for info in zf.infolist():
        if info.is_dir() or not info.filename.startswith("META-INF/services/"):
            continue
        lines = zf.read(info).decode("utf-8", "replace").splitlines()
        bucket = services.setdefault(info.filename, [])
        seen = set(bucket)
        for line in lines:
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if stripped not in seen:
                bucket.append(stripped)
                seen.add(stripped)

with open(deps_tsv, encoding="utf-8") as f:
    rows = [line.rstrip("\n").split("\t") for line in f if line.strip()]

for idx, (kind, name, path) in enumerate(rows):
    if kind == "jar":
        jar_paths.append(path)
        with zipfile.ZipFile(path) as zf:
            record_services(zf)
    elif kind == "aar":
        stem = name[:-4] if name.lower().endswith(".aar") else name
        prefix = f"{idx:03d}-{stem}"
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            if "classes.jar" in names:
                out_jar = os.path.join(jars_dir, f"{prefix}-classes.jar")
                with open(out_jar, "wb") as out:
                    out.write(zf.read("classes.jar"))
                jar_paths.append(out_jar)
                with zipfile.ZipFile(out_jar) as cj:
                    record_services(cj)
            for member in sorted(names):
                if member.startswith("libs/") and member.endswith(".jar"):
                    lib_name = os.path.basename(member)
                    out_jar = os.path.join(jars_dir, f"{prefix}-{lib_name}")
                    with open(out_jar, "wb") as out:
                        out.write(zf.read(member))
                    jar_paths.append(out_jar)
                    with zipfile.ZipFile(out_jar) as lj:
                        record_services(lj)
            res_members = [m for m in names if m.startswith("res/") and not m.endswith("/")]
            if res_members:
                out_res = os.path.join(res_dir, prefix)
                os.makedirs(out_res, exist_ok=True)
                for member in res_members:
                    rel = member[4:]
                    dest = os.path.join(out_res, rel)
                    os.makedirs(os.path.dirname(dest), exist_ok=True)
                    with open(dest, "wb") as out:
                        out.write(zf.read(member))
                res_paths.append(out_res)
                if "AndroidManifest.xml" in names:
                    try:
                        root = ET.fromstring(zf.read("AndroidManifest.xml"))
                        pkg = root.attrib.get("package", "").strip()
                        if pkg and pkg not in seen_pkgs:
                            r_pkgs.append(pkg)
                            seen_pkgs.add(pkg)
                    except ET.ParseError:
                        pass

for rel_path, lines in sorted(services.items()):
    dest = os.path.join(meta_dir, rel_path)
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    with open(dest, "w", encoding="utf-8") as out:
        out.write("\n".join(lines) + "\n")

with open(jars_list, "w", encoding="utf-8") as f:
    for p in jar_paths:
        f.write(p + "\n")
with open(res_list, "w", encoding="utf-8") as f:
    for p in res_paths:
        f.write(p + "\n")
with open(pkgs_file, "w", encoding="utf-8") as f:
    f.write(":".join(r_pkgs))
PY
  while IFS= read -r jp; do
    [ -n "$jp" ] && EXTRA_JARS+=("$jp")
  done < "$DEPS_JARS_LIST"
  while IFS= read -r rp; do
    [ -n "$rp" ] && AAR_RES_DIRS+=("$rp")
  done < "$DEPS_RES_LIST"
  EXTRA_R_PKGS="$(cat "$DEPS_PKGS_FILE")"
  echo "Prepared ${#EXTRA_JARS[@]} runtime JARs and ${#AAR_RES_DIRS[@]} AAR resource bundles"
fi

# Generate dev.invar.R (and AAR R classes) and compiled resources.
INVAR_RES_DIR="$INVAR_DIR/android/app/src/main/res"
if [ -n "$BUILD_TOOLS_DIR" ] && [ -x "$BUILD_TOOLS_DIR/aapt2" ] && [ -d "$INVAR_RES_DIR" ]; then
  AAPT2="$BUILD_TOOLS_DIR/aapt2"
  AAPT2_RES_ZIPS=()
  aar_idx=0
  for rdir in "${AAR_RES_DIRS[@]+"${AAR_RES_DIRS[@]}"}"; do
    aar_zip="$APK_WORK/res-aar-${aar_idx}.zip"
    "$AAPT2" compile --dir "$rdir" -o "$aar_zip"
    AAPT2_RES_ZIPS+=("$aar_zip")
    aar_idx=$((aar_idx + 1))
  done
  "$AAPT2" compile --dir "$INVAR_RES_DIR" -o "$APK_WORK/invar-res.zip"
  AAPT2_RES_ZIPS+=("$APK_WORK/invar-res.zip")
  "$AAPT2" link \
    -o "$APK_WORK/base.apk" \
    -I "$ANDROID_JAR" \
    --manifest "$SCRIPT_DIR/AndroidManifest.xml" \
    --min-sdk-version "$API_LEVEL" \
    --target-sdk-version "$COMPILE_SDK" \
    --version-code 1 \
    --version-name "0.1.0" \
    --auto-add-overlay \
    --extra-packages "$EXTRA_R_PKGS" \
    --java "$GEN_DIR" \
    "${AAPT2_RES_ZIPS[@]}"
else
  if [ "$BUILD_APK" -eq 1 ]; then
    echo "ERROR: aapt2 or Invar Android res directory missing." >&2
    exit 1
  fi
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

COMPILE_CP="$ANDROID_JAR"
for j in "${EXTRA_JARS[@]+"${EXTRA_JARS[@]}"}"; do
  COMPILE_CP="$COMPILE_CP:$j"
done
if [ "$DEPS_RESOLVED" -eq 1 ] && [ "${#EXTRA_JARS[@]}" -gt 0 ]; then
  "$JAVAC_BIN" -proc:none -source 17 -target 17 -cp "$COMPILE_CP" -d "$CLS_DIR" "${JAVA_FILES[@]}"
else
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
  echo "Note: Gradle/INVAR_ANDROID_JARS_DIR unavailable; compiling DropPass host + Invar core classes without optional AndroidX/Media3 view wrappers."
  "$JAVAC_BIN" -proc:none -source 17 -target 17 -cp "$COMPILE_CP" -d "$CLS_DIR" "${FILTERED_FILES[@]}"
fi

if [ "$BUILD_APK" -eq 0 ]; then
  echo "Android native library (libinvar_android.so) and Java host sources built cleanly."
  echo "Pass --build-apk to assemble and sign DropPass-debug.apk."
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
if [ "${#EXTRA_JARS[@]}" -eq 0 ]; then
  echo "ERROR: No runtime dependency JARs resolved for --build-apk." >&2
  exit 1
fi

D8="$BUILD_TOOLS_DIR/d8"
ZIPALIGN="$BUILD_TOOLS_DIR/zipalign"
APKSIGNER="$BUILD_TOOLS_DIR/apksigner"
DEXDUMP="$BUILD_TOOLS_DIR/dexdump"

cp "$SO_OUT" "$APK_WORK/lib/arm64-v8a/libinvar_android.so"

APP_CLASSES_JAR="$APK_WORK/app-classes.jar"
"$JAR_BIN" cf "$APP_CLASSES_JAR" -C "$CLS_DIR" .
"$D8" --min-api "$API_LEVEL" --lib "$ANDROID_JAR" --output "$APK_WORK/dex" "$APP_CLASSES_JAR" "${EXTRA_JARS[@]}"

# Fail-closed completeness gate: verify every essential runtime class descriptor
# is actually present in the generated DEX files before packaging/signing.
REQUIRED_DEX_CLASSES=(
  'Lai/droppass/mobile/MainActivity;'
  'Lai/droppass/mobile/DropPassBridge;'
  'Lai/droppass/mobile/DropPassKeystore;'
  'Lai/droppass/mobile/DropPassAuth;'
  'Ldev/invar/MainActivity;'
  'Ldev/invar/Folds;'
  'Ldev/invar/NativeViews;'
  'Landroidx/window/layout/WindowInfoTracker;'
  'Landroidx/window/java/layout/WindowInfoTrackerCallbackAdapter;'
  'Landroidx/core/util/Consumer;'
  'Landroidx/webkit/WebViewCompat;'
  'Landroidx/media3/exoplayer/ExoPlayer;'
  'Lkotlin/jvm/internal/Reflection;'
  'Lkotlin/Unit;'
  'Lkotlinx/coroutines/Dispatchers;'
  'Lkotlinx/coroutines/flow/Flow;'
  'Lkotlinx/coroutines/android/AndroidDispatcherFactory;'
  'Lorg/jspecify/annotations/Nullable;'
  'Lcom/google/common/util/concurrent/ListenableFuture;'
)
DEX_FILES=("$APK_WORK"/dex/classes*.dex)
if [ ! -f "${DEX_FILES[0]}" ]; then
  echo "ERROR: d8 produced no classes*.dex files." >&2
  exit 1
fi
python3 - "$DEXDUMP" "$APK_WORK/dex" "${REQUIRED_DEX_CLASSES[@]}" <<'PY'
import glob, os, re, subprocess, sys

dexdump = sys.argv[1]
dex_dir = sys.argv[2]
required = sys.argv[3:]
dex_files = sorted(glob.glob(os.path.join(dex_dir, "classes*.dex")))
found = set()
if os.path.isfile(dexdump) and os.access(dexdump, os.X_OK):
    pat = re.compile(r"Class descriptor\s*:\s*'([^']+)'")
    for df in dex_files:
        proc = subprocess.run([dexdump, df], stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8", errors="replace", check=True)
        for line in proc.stdout.splitlines():
            m = pat.search(line)
            if m:
                found.add(m.group(1))
else:
    # Minimal DEX string-table fallback if dexdump is unavailable.
    import struct
    for df in dex_files:
        data = open(df, "rb").read()
        string_ids_size, string_ids_off = struct.unpack_from("<II", data, 56)
        for i in range(string_ids_size):
            str_off, = struct.unpack_from("<I", data, string_ids_off + i * 4)
            pos = str_off
            shift = 0
            while True:
                b = data[pos]
                pos += 1
                if (b & 0x80) == 0:
                    break
                shift += 7
            end = data.find(b"\x00", pos)
            if end != -1:
                s = data[pos:end].decode("utf-8", "ignore")
                if s.startswith("L") and s.endswith(";"):
                    found.add(s)

missing = [c for c in required if c not in found]
if missing:
    sys.stderr.write("ERROR: DEX runtime completeness check failed; missing required classes:\n")
    for c in missing:
        sys.stderr.write(f"  - {c}\n")
    sys.exit(1)
print(f"DEX completeness check passed ({len(required)} required runtime classes present across {len(dex_files)} dex file(s)).")
PY

cp "$APK_WORK/base.apk" "$APK_WORK/unsigned.apk"
(cd "$APK_WORK/dex" && zip -Xq "$APK_WORK/unsigned.apk" classes*.dex)
# Store native library uncompressed for direct 16 KB page-aligned mmap on Android 15+.
(cd "$APK_WORK" && zip -0Xq "$APK_WORK/unsigned.apk" lib/arm64-v8a/libinvar_android.so)
if [ -d "$META_INF_DIR/META-INF/services" ]; then
  (cd "$META_INF_DIR" && zip -rXq "$APK_WORK/unsigned.apk" META-INF/services)
fi
if ! unzip -Z1 "$APK_WORK/unsigned.apk" | grep -qx 'META-INF/services/kotlinx.coroutines.internal.MainDispatcherFactory'; then
  echo "ERROR: APK missing META-INF/services/kotlinx.coroutines.internal.MainDispatcherFactory." >&2
  exit 1
fi
ZIPALIGN_HELP="$("$ZIPALIGN" 2>&1 || true)"
if grep -qF -- '-P <pagesize_kb>' <<< "$ZIPALIGN_HELP"; then
  "$ZIPALIGN" -f -P 16 4 "$APK_WORK/unsigned.apk" "$APK_WORK/aligned.apk"
else
  "$ZIPALIGN" -f -p 4 "$APK_WORK/unsigned.apk" "$APK_WORK/aligned.apk"
fi

DEBUG_KS="$APK_WORK/debug.keystore"
"$KEYTOOL_BIN" -genkeypair -v -keystore "$DEBUG_KS" -storepass android -alias androiddebugkey \
  -keypass android -keyalg RSA -keysize 2048 -validity 10000 \
  -dname "CN=Android Debug,O=Android,C=US" >/dev/null 2>&1

FINAL_APK="$OUT_DIR/DropPass-debug.apk"
"$APKSIGNER" sign --ks "$DEBUG_KS" --ks-pass pass:android --key-pass pass:android \
  --out "$FINAL_APK" "$APK_WORK/aligned.apk"
"$APKSIGNER" verify --verbose "$FINAL_APK"
echo "Built and signed debug APK: $FINAL_APK ($(wc -c < "$FINAL_APK" | tr -d ' ') bytes)"
