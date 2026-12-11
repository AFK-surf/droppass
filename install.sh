#!/usr/bin/env bash

main() {
    set -euo pipefail

    release_root=https://github.com/AFK-surf/droppass/releases
    public_key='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'
    destination="${DROPPASS_INSTALL_DIR:-$HOME/.local/bin}"

    case "$destination" in
        /*) ;;
        *) destination="$PWD/$destination" ;;
    esac

    case "$(uname -s)-$(uname -m)" in
        Darwin-arm64) platform=macos-arm64; verifier_sha='f6e1559a4e61a1a15181821fcb9e21b3b779016001c9df4496480518879a6bc3' ;;
        Darwin-*) echo "Droppass for macOS requires Apple silicon." >&2; exit 1 ;;
        Linux-x86_64) platform=linux-x64; verifier_sha='23ad6e66e5789d8def424f78f9df2ba6a90db57c02a1a284751a2a646c853cf1' ;;
        *) echo "Use the archive for your platform from Droppass Releases." >&2; exit 1 ;;
    esac

    fetch() {
        curl --proto '=https' --proto-redir '=https' --fail --silent --show-error --location "$1" --output "$2"
    }

    check_sha256() {
        local expected=$1 file=$2 calculated
        [[ "$expected" =~ ^[0-9a-f]{64}$ ]] || return 1
        if command -v sha256sum >/dev/null; then
            calculated=$(sha256sum "$file") || return 1
        else
            calculated=$(shasum -a 256 "$file") || return 1
        fi
        if [[ "${calculated%% *}" != "$expected" ]]; then
            echo "SHA-256 mismatch for $file" >&2
            return 1
        fi
    }

    umask 077
    stage="$(mktemp -d)"
    trap 'rm -rf "$stage"' EXIT
    cd "$stage"

    verifier="droppass-release-verifier-$platform"
    verifier_url="$release_root/latest/download/$verifier"
    if [[ "$platform" == macos-arm64 ]]; then
        if status=$(curl --proto '=https' --proto-redir '=https' --fail --silent --location \
            --write-out '%{http_code}' "$verifier_url" --output "$verifier"); then
            :
        elif [[ "$status" == 404 ]]; then
            echo "Droppass for macOS is coming soon." >&2
            exit 1
        else
            echo "Could not download the Droppass macOS verifier (HTTP $status)." >&2
            exit 1
        fi
    else
        fetch "$verifier_url" "$verifier"
    fi
    check_sha256 "$verifier_sha" "$verifier"
    chmod 700 "$verifier"
    fetch "$release_root/latest/download/latest.json" latest.json
    fetch "$release_root/latest/download/latest.json.sig" latest.json.sig

    archive="droppass-cli-$platform.tar.gz"
    asset=$("./$verifier" "$public_key" latest.json latest.json.sig "$archive")
    read -r version archive_sha extra <<< "$asset"
    [[ "$version" =~ ^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$ ]]
    [[ "$archive_sha" =~ ^[0-9a-f]{64}$ && -z "$extra" ]]
    fetch "$release_root/download/v$version/$archive" "$archive"
    check_sha256 "$archive_sha" "$archive"
    tar -xOzf "$archive" droppass > droppass
    mkdir -p "$destination"
    install -m 755 droppass "$destination/droppass"
    echo "Installed $destination/droppass"
}

main "$@"
