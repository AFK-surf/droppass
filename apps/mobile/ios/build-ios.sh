#!/usr/bin/env bash
# Assemble a runnable DropPass.app for iOS (arm64 simulator or device) using
# apps/mobile/native + pinned Pion runtime + Invar Metal host + XcodeGen/xcodebuild.
# Team D9AAN3VJK8 / Bundle ID ai.droppass.mobile (never create new certificates or ASC keys).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"

SDK="${INVAR_IOS_SDK:-iphonesimulator}"
ARCH="${INVAR_IOS_ARCH:-arm64}"
MIN_VER="${INVAR_IOS_MIN:-16.0}"
TARGET="${PION_IOS_TARGET:-$(if [ "$SDK" = "iphoneos" ]; then echo ios_arm64; else echo ios_sim_arm64; fi)}"
PIONC="${PIONC:-pionc}"
PION_SRC="${PION_SRC:-}"
INVAR_DIR="${INVAR_DIR:-}"
OUT_DIR="${OUT_DIR:-$APP_DIR/out/ios}"
LIB_DIR="$OUT_DIR/libs"
DERIVED_DIR="$OUT_DIR/DerivedData"
BUNDLE_ID="ai.droppass.mobile"
TEAM_ID="${DEVELOPMENT_TEAM:-D9AAN3VJK8}"
CONFIG="${IOS_CONFIGURATION:-Debug}"

echo "DropPass iOS build configuration:"
echo "  Bundle ID : $BUNDLE_ID"
echo "  Team ID   : $TEAM_ID"
echo "  SDK       : $SDK"
echo "  Target    : $TARGET"
echo "  Config    : $CONFIG"
echo "  Info.plist: $SCRIPT_DIR/Info.plist"

if ! command -v plutil >/dev/null 2>&1; then
  echo "ERROR: plutil is required to validate Info.plist." >&2
  exit 1
fi
plutil -lint "$SCRIPT_DIR/Info.plist"
for key in InvarEdge CADisableMinimumFrameDurationOnPhone NSFaceIDUsageDescription CFBundleIdentifier; do
  /usr/libexec/PlistBuddy -c "Print :$key" "$SCRIPT_DIR/Info.plist" >/dev/null || {
    echo "ERROR: Info.plist missing required key $key" >&2
    exit 1
  }
done
for src in DropPassKeychain.h DropPassKeychain.m DropPassAuth.h DropPassAuth.m DropPassHostBridge.h DropPassHostBridge.m project.yml; do
  if [ ! -f "$SCRIPT_DIR/$src" ]; then
    echo "ERROR: Missing iOS host file: $SCRIPT_DIR/$src" >&2
    exit 1
  fi
done

if [ "${1:-}" = "--dry-run" ]; then
  if command -v xcodegen >/dev/null 2>&1; then
    echo "XcodeGen available: $(xcodegen --version)"
  fi
  echo "Dry-run checked Info.plist, project.yml, and iOS host sources (no binary built)."
  exit 0
fi

if ! command -v "$PIONC" >/dev/null 2>&1; then
  echo "ERROR: pionc compiler not found ($PIONC)." >&2
  exit 1
fi
if [ -z "$INVAR_DIR" ] || [ ! -d "$INVAR_DIR/packages/host/native" ]; then
  echo "ERROR: INVAR_DIR must point to pinned invar@d3cf3d58 checkout (missing packages/host/native)." >&2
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
if ! command -v xcodegen >/dev/null 2>&1; then
  echo "ERROR: xcodegen is required to generate DropPassMobile.xcodeproj." >&2
  exit 1
fi

mkdir -p "$LIB_DIR" "$DERIVED_DIR"

echo "==> [1/4] Type-checking apps/mobile/native"
"$PIONC" check "$APP_DIR/native"

echo "==> [2/4] Building libdroppass_mobile_native.a ($TARGET)"
APP_LIB="$LIB_DIR/libdroppass_mobile_native.a"
rm -f "$APP_LIB"
"$PIONC" build --release --target "$TARGET" --emit-staticlib "$APP_LIB" "$APP_DIR/native"
if [ ! -s "$APP_LIB" ]; then
  echo "ERROR: Expected non-empty static library at $APP_LIB" >&2
  exit 1
fi

echo "==> [3/4] Compiling Pion runtime for $SDK ($ARCH, iOS $MIN_VER+)"
IOS_SDK_PATH="$(xcrun --sdk "$SDK" --show-sdk-path)"
IOS_CLANG="$(xcrun --sdk "$SDK" -f clang)"
IOS_AR="$(xcrun --sdk "$SDK" -f ar)"
IOS_RANLIB="$(xcrun --sdk "$SDK" -f ranlib)"
if [ "$SDK" = "iphoneos" ]; then
  MIN_FLAG="-miphoneos-version-min=$MIN_VER"
else
  MIN_FLAG="-mios-simulator-version-min=$MIN_VER"
fi
RT_OBJ_DIR="$OUT_DIR/rt-obj"
mkdir -p "$RT_OBJ_DIR"
RT_FLAGS=(-isysroot "$IOS_SDK_PATH" -arch "$ARCH" "$MIN_FLAG" -Os -I"$PION_SRC/runtime")
"$IOS_CLANG" "${RT_FLAGS[@]}" -DPION_RT_CORE_ONLY -c "$PION_SRC/runtime/pion_rt.c" -o "$RT_OBJ_DIR/pion_rt.o"
"$IOS_CLANG" "${RT_FLAGS[@]}" -DPION_RT_IO_ONLY -c "$PION_SRC/runtime/pion_rt.c" -o "$RT_OBJ_DIR/pion_io.o"
"$IOS_CLANG" "${RT_FLAGS[@]}" -c "$PION_SRC/runtime/pion_math.c" -o "$RT_OBJ_DIR/pion_math.o"
"$IOS_CLANG" "${RT_FLAGS[@]}" -c "$PION_SRC/runtime/pion_budget_stub.c" -o "$RT_OBJ_DIR/pion_budget_stub.o"
RT_LIB="$LIB_DIR/libpionrt_ios.a"
rm -f "$RT_LIB"
"$IOS_AR" rcs "$RT_LIB" "$RT_OBJ_DIR/pion_rt.o" "$RT_OBJ_DIR/pion_io.o" "$RT_OBJ_DIR/pion_math.o" "$RT_OBJ_DIR/pion_budget_stub.o"
"$IOS_RANLIB" "$RT_LIB"

echo "==> [4/4] Generating Xcode project and assembling DropPass.app"
PROJECT_DIR="$OUT_DIR/xcodeproj"
rm -rf "$PROJECT_DIR"
mkdir -p "$PROJECT_DIR"
for f in DropPassKeychain.h DropPassKeychain.m DropPassAuth.h DropPassAuth.m DropPassHostBridge.h DropPassHostBridge.m Info.plist; do
  ln -sf "$SCRIPT_DIR/$f" "$PROJECT_DIR/$f"
done
xcodegen generate --spec "$SCRIPT_DIR/project.yml" --project "$PROJECT_DIR" --project-root "$PROJECT_DIR"

SIGN_ARGS=()
if [ "$SDK" = "iphonesimulator" ]; then
  SIGN_ARGS=(CODE_SIGNING_ALLOWED=YES CODE_SIGNING_IDENTITY="-")
else
  SIGN_ARGS=(DEVELOPMENT_TEAM="$TEAM_ID" CODE_SIGNING_ALLOWED=NO)
fi

xcodebuild \
  -project "$PROJECT_DIR/DropPassMobile.xcodeproj" \
  -scheme DropPassMobile \
  -configuration "$CONFIG" \
  -sdk "$SDK" \
  -arch "$ARCH" \
  -derivedDataPath "$DERIVED_DIR" \
  INVAR_DIR="$INVAR_DIR" \
  INFOPLIST_FILE="$SCRIPT_DIR/Info.plist" \
  ENABLE_DEBUG_DYLIB=NO \
  LIBRARY_SEARCH_PATHS="$LIB_DIR" \
  OTHER_LDFLAGS="-Wl,-objc_stubs_small -Wl,-force_load,$APP_LIB $RT_LIB -lz -liconv -framework Foundation -framework UIKit -framework Metal -framework QuartzCore -framework CoreText -framework CoreGraphics -framework CoreImage -framework ImageIO -framework CoreFoundation -framework AVFoundation -framework CoreMedia -framework CoreVideo -framework VideoToolbox -framework WebKit -framework Security -framework Network -framework AuthenticationServices -framework UniformTypeIdentifiers -framework UserNotifications -framework GameController -framework CoreMotion -framework Photos -framework PhotosUI -framework SafariServices -framework CoreMIDI -framework LocalAuthentication" \
  OTHER_CFLAGS="-DINVAR_IOS_PHOTOS=1" \
  "${SIGN_ARGS[@]}" \
  build

APP_BUNDLE="$DERIVED_DIR/Build/Products/${CONFIG}-${SDK}/DropPass.app"
APP_BIN="$APP_BUNDLE/DropPass"
if [ ! -x "$APP_BIN" ]; then
  echo "ERROR: Expected executable DropPass.app at $APP_BIN" >&2
  exit 1
fi
APP_SYMS="$(nm -g "$APP_BIN")"
for sym in _droppass_platform_storage_path _droppass_platform_read_key_bundle _droppass_platform_auth_check _droppass_platform_register_push _droppass_platform_take_pending_oauth_url _droppass_ios_keychain_read_or_create_bundle _droppass_ios_auth_evaluate _mb_host_run; do
  grep -q " T ${sym}$" <<< "$APP_SYMS" || {
    echo "ERROR: Missing expected symbol $sym in $APP_BIN" >&2
    exit 1
  }
done
if ! otool -L "$APP_BIN" | grep -q '/Photos.framework/'; then
  echo "ERROR: $APP_BIN does not link Photos.framework" >&2
  exit 1
fi
if strings "$APP_BIN" | grep -q 'INVAR_IOS_PHOTOS'; then
  echo "ERROR: $APP_BIN contains INVAR_IOS_PHOTOS fallback string (mb_not_built_in)" >&2
  exit 1
fi

echo "Built runnable iOS app bundle: $APP_BUNDLE"
file "$APP_BIN"
ls -lh "$APP_BIN"
