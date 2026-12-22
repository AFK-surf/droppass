#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
output="${1:?pass the release output directory}"
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) platform=linux-x64; executable=droppass ;;
    Darwin-arm64) platform=macos-arm64; executable=droppass ;;
    MINGW*-x86_64 | MSYS*-x86_64) platform=windows-x64; executable=droppass.exe ;;
    *) echo "Unsupported release host" >&2; exit 1 ;;
esac
mkdir -p "$output"
output="$(cd "$output" && pwd)"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/cli"

(cd "$root" && "${PIONC:-pionc}" build --release apps/cli -o "$stage/cli/$executable")
"$stage/cli/$executable" version
name="droppass-cli-$platform"
if [[ "$platform" == windows-x64 ]]; then
    archive="$name.zip"
else
    archive="$name.tar.gz"
fi
python3 "$root/scripts/release/archive.py" "$stage/cli/$executable" "$output/$archive"
(
    cd "$output"
    if command -v sha256sum >/dev/null; then
        sha256sum "$archive" > "$archive.sha256"
    else
        shasum -a 256 "$archive" > "$archive.sha256"
    fi
)
