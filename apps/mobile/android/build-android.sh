#!/usr/bin/env bash
# Build the DropPass Mobile static Pion library (libdroppass_mobile.a) for Android
# (arm64-v8a) using the pinned Pion + Invar Android host.
# NOTE: This script produces libdroppass_mobile.a and validates the manifest skeleton;
# APK assembly requires Gradle + Android NDK/SDK host linking.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
PIONC="${PIONC:-pionc}"
INVAR_DIR="${INVAR_DIR:-}"
OUT_DIR="${OUT_DIR:-$APP_DIR/out/android}"

echo "DropPass Android build configuration:"
echo "  Application ID: ai.droppass.mobile"
echo "  minSdk / ABI  : 26 / arm64-v8a"
echo "  Manifest      : $SCRIPT_DIR/AndroidManifest.xml"

# Verify mandatory manifest keys (edge-to-edge + biometric + GLES3 + back callback).
for needle in 'dev.invar.edge' 'android.permission.USE_BIOMETRIC' 'android.permission.POST_NOTIFICATIONS' 'enableOnBackInvokedCallback="true"' 'glEsVersion="0x00030000"'; do
  grep -q "$needle" "$SCRIPT_DIR/AndroidManifest.xml" || {
    echo "ERROR: AndroidManifest.xml missing $needle" >&2
    exit 1
  }
done

if [ "${1:-}" = "--dry-run" ]; then
  echo "Dry-run checked AndroidManifest.xml and configuration only (Gradle build not validated; no binary was built)."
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

HOST_SCRIPT="$INVAR_DIR/scripts/check-android-host.sh"
if [ ! -f "$HOST_SCRIPT" ]; then
  echo "ERROR: Missing Invar Android host script: $HOST_SCRIPT" >&2
  exit 1
fi

mkdir -p "$OUT_DIR"

"$PIONC" check "$APP_DIR"
bash "$HOST_SCRIPT" --static-only
STATIC_LIB="$OUT_DIR/libdroppass_mobile.a"
rm -f "$STATIC_LIB"
"$PIONC" build --release --target android_arm64 --emit-staticlib "$STATIC_LIB" "$APP_DIR"

if [ ! -s "$STATIC_LIB" ]; then
  echo "ERROR: Expected non-empty static library at $STATIC_LIB" >&2
  exit 1
fi

echo "Built static library: $STATIC_LIB (AndroidManifest.xml validated for ai.droppass.mobile)."
echo "Note: Gradle build validation and signed APK assembly still require Android NDK/SDK host linking."
