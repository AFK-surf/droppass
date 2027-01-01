#!/usr/bin/env bash
# Build the DropPass Mobile static Pion library (libdroppass_mobile.a) for iOS
# (arm64 simulator or device) using the pinned Pion + Invar host.
# Team D9AAN3VJK8 / Bundle ID ai.droppass.mobile (never create new certificates or ASC keys).
# NOTE: This script produces libdroppass_mobile.a and validates Info.plist only;
# project.yml validation and signed .app/.ipa assembly require XcodeGen and signing.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"

SDK="${INVAR_IOS_SDK:-iphonesimulator}"
TARGET="${PION_IOS_TARGET:-$(if [ "$SDK" = "iphoneos" ]; then echo ios_arm64; else echo ios_sim_arm64; fi)}"
PIONC="${PIONC:-pionc}"
INVAR_DIR="${INVAR_DIR:-}"
OUT_DIR="${OUT_DIR:-$APP_DIR/out/ios}"
BUNDLE_ID="ai.droppass.mobile"
TEAM_ID="${DEVELOPMENT_TEAM:-D9AAN3VJK8}"

echo "DropPass iOS build configuration:"
echo "  Bundle ID : $BUNDLE_ID"
echo "  Team ID   : $TEAM_ID"
echo "  SDK       : $SDK"
echo "  Target    : $TARGET"
echo "  Info.plist: $SCRIPT_DIR/Info.plist"

# Verify Info.plist contains mandatory Invar + 120Hz + Face ID keys.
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

if [ "${1:-}" = "--dry-run" ]; then
  echo "Dry-run checked Info.plist and configuration only (project.yml not validated; no binary was built)."
  exit 0
fi

if ! command -v "$PIONC" >/dev/null 2>&1; then
  echo "ERROR: pionc compiler not found ($PIONC)." >&2
  exit 1
fi

if [ -z "$INVAR_DIR" ]; then
  echo "ERROR: INVAR_DIR is required (path to pinned invar@d3cf3d58 checkout); refusing to exit 0 without building." >&2
  exit 1
fi

HOST_SCRIPT="$INVAR_DIR/scripts/check-ios-host.sh"
if [ ! -f "$HOST_SCRIPT" ]; then
  echo "ERROR: Missing Invar iOS host script: $HOST_SCRIPT" >&2
  exit 1
fi

mkdir -p "$OUT_DIR"

"$PIONC" check "$APP_DIR"
bash "$HOST_SCRIPT" --build-only
STATIC_LIB="$OUT_DIR/libdroppass_mobile.a"
rm -f "$STATIC_LIB"
"$PIONC" build --release --target "$TARGET" --emit-staticlib "$STATIC_LIB" "$APP_DIR"

if [ ! -s "$STATIC_LIB" ]; then
  echo "ERROR: Expected non-empty static library at $STATIC_LIB" >&2
  exit 1
fi

echo "Built static library: $STATIC_LIB (Info.plist validated for $BUNDLE_ID / Team $TEAM_ID)."
echo "Note: project.yml validation and signed DropPass.app/.ipa assembly still require XcodeGen + host linking."
