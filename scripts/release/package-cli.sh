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
    executable_path="$(cygpath -aw "$stage/cli/$executable")"
    archive_path="$(cygpath -aw "$output/$archive")"
    DROPPASS_CLI_EXE="$executable_path" DROPPASS_CLI_ARCHIVE="$archive_path" \
        pwsh -NoProfile -Command 'Compress-Archive -LiteralPath $env:DROPPASS_CLI_EXE -DestinationPath $env:DROPPASS_CLI_ARCHIVE -Force'
else
    archive="$name.tar.gz"
    tar -C "$stage/cli" -czf "$output/$archive" "$executable"
fi
(
    cd "$output"
    if command -v sha256sum >/dev/null; then
        sha256sum "$archive" > "$archive.sha256"
    else
        shasum -a 256 "$archive" > "$archive.sha256"
    fi
)
