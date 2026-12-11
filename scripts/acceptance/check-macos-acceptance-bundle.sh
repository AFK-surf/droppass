#!/usr/bin/env bash
set -euo pipefail

artifact_dir="$(cd "${1:?pass the downloaded macOS artifact directory}" && pwd)"
cd "$artifact_dir"
dmgs=(Droppass-*-macos-arm64-unsigned.dmg)
test "${#dmgs[@]}" -eq 1
dmg="${dmgs[0]}"
zip="${dmg%.dmg}.app.zip"
test -f "$dmg"
test -f "$zip"
shasum -a 256 -c "$dmg.sha256"

fixture=$(mktemp -d /tmp/droppass-macos-accept.XXXXXXXX)
mount="$fixture/mount"
attached=0
cleanup() {
    if [[ "$attached" == 1 ]]; then hdiutil detach "$mount" >&2 || return; fi
    python3 -c 'import shutil, sys; shutil.rmtree(sys.argv[1])' "$fixture"
}
trap cleanup EXIT
mkdir "$mount" "$fixture/zip"
hdiutil attach -readonly -nobrowse -mountpoint "$mount" "$dmg"
attached=1
ditto -x -k "$zip" "$fixture/zip"
for app in "$mount/Droppass.app" "$fixture/zip/Droppass.app"; do
    codesign --verify --deep --strict "$app"
    identity=$(codesign -dv "$app" 2>&1)
    [[ "$identity" == *'Signature=adhoc'* ]]
    test -x "$app/Contents/MacOS/droppass-vault"
    test -x "$app/Contents/MacOS/farview/pion-host"
    test -x "$app/Contents/MacOS/farview/pion-app"
    test -r "$app/Contents/MacOS/DROPPASS_RELEASE.json"
    sh -n "$app/Contents/MacOS/farview/pion-host"
    codesign --verify --strict "$app/Contents/MacOS/farview/bin/host"
done
