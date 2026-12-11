#!/usr/bin/env bash
set -euo pipefail

run_id="${1:?pass the GitHub Actions run ID}"
expected_head="${2:?pass the exact Droppass head SHA}"
repo=AFK-surf/droppass
root="$PWD"
script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
actual_head="$(gh run view "$run_id" -R "$repo" --json headSha --jq .headSha)"
[[ "$actual_head" == "$expected_head" ]]
echo "Droppass head: $actual_head"

art="$root/f039-macos-$run_id"
mkdir -p "$art/package"
if ! ls "$art"/Droppass-*-macos-arm64-unsigned.dmg.sha256 >/dev/null 2>&1; then
    gh run download "$run_id" -R "$repo" -n droppass-macOS-ARM64 -D "$art"
fi
bash "$script_dir/check-macos-acceptance-bundle.sh" "$art"
ditto -x -k "$art"/Droppass-*-macos-arm64-unsigned.app.zip "$art/package"
app="$art/package/Droppass.app"
helpers="$app/Contents/MacOS/farview"
test -x "$helpers/pion-host"
test -x "$helpers/pion-app"
sw_vers
DROPPASS_CAPTURE_PAGE_DELAY=3.2 DROPPASS_CAPTURE_EVIDENCE="$art/delayed-save.png" \
    python3 "$script_dir/final-packaged-farview.py" "$helpers"
# Note: requires an external Farview checkout at ./farview-capture-handshake/tools/capture_fixture.py
python3 farview-capture-handshake/tools/capture_fixture.py \
    "$helpers/pion-host" "$helpers/pion-app" "$art/save-and-close.png"
echo "F039 evidence: $art"
