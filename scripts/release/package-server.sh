#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
invar="${1:?pass the pinned Invar CLI script}"
output="${2:?pass the release output directory}"
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) platform=linux-x64 ;;
    Linux-aarch64 | Linux-arm64) platform=linux-arm64 ;;
    *) echo "The server archive builds on Linux" >&2; exit 1 ;;
esac
mkdir -p "$output"
output="$(cd "$output" && pwd)"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
package="$stage/droppass-server-$platform"
mkdir -p "$package/web"

DROPPASS_OUT="$package/droppass-server" bash "$root/server/scripts/build-native.sh"
python3 "$root/scripts/build-web.py" --invar "$invar" --out "$package/web"
install -m 755 "$root/scripts/release/start-server.sh" "$package/start.sh"
install -m 644 "$root/server/LICENSE-open-loop" "$package/LICENSE-open-loop"
install -m 644 "$root/server/DEPLOY.md" "$package/DEPLOY.md"

archive="droppass-server-$platform.tar.gz"
python3 "$root/scripts/release/archive.py" "$package" "$output/$archive"
(cd "$output" && sha256sum "$archive" > "$archive.sha256")
