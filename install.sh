#!/usr/bin/env bash

main() (
    set -euo pipefail
    source_dir="${1:-}"
    if [[ -z "$source_dir" && -n "${BASH_SOURCE[0]:-}" ]]; then
        script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
    else
        script_dir=""
    fi
    download_base='@DROPPASS_DOWNLOAD_BASE@'
    destination="${DROPPASS_INSTALL_DIR:-$HOME/.local/bin}"
    case "$(uname -s)-$(uname -m)" in
        Darwin-arm64) platform=macos-arm64 ;;
        Linux-x86_64) platform=linux-x64 ;;
        *) echo "Use the archive and installer for your platform" >&2; exit 1 ;;
    esac
    archive="droppass-cli-$platform.tar.gz"
    case "$platform" in
        macos-arm64) expected='@DROPPASS_CLI_MACOS_SHA256@' ;;
        linux-x64) expected='@DROPPASS_CLI_LINUX_SHA256@' ;;
    esac
    stage="$(mktemp -d)"
    trap 'rm -rf "$stage"' EXIT
    if [[ -z "$source_dir" && -n "$script_dir" && -f "$script_dir/$archive" ]]; then
        source_dir="$script_dir"
    fi
    if [[ -n "$source_dir" ]]; then
        cp "$source_dir/$archive" "$stage/"
        if [[ ! "$expected" =~ ^[0-9a-f]{64}$ ]]; then
            read -r expected _ < "$source_dir/$archive.sha256"
        fi
    else
        if [[ "$download_base" != https://* || ! "$expected" =~ ^[0-9a-f]{64}$ ]]; then
            echo "No download base is configured. Pass a directory containing the archive and its checksum." >&2
            exit 1
        fi
        curl --proto '=https' --proto-redir '=https' -fsSL "$download_base/$archive" -o "$stage/$archive"
    fi
    [[ "$expected" =~ ^[0-9a-f]{64}$ ]]
    printf '%s  %s\n' "$expected" "$archive" > "$stage/checksum"
    (
        cd "$stage"
        if command -v sha256sum >/dev/null; then
            sha256sum -c checksum
        else
            shasum -a 256 -c checksum
        fi
        tar -xOzf "$archive" droppass > installed-binary
    )
    mkdir -p "$destination"
    install -m 755 "$stage/installed-binary" "$destination/droppass"
    echo "Installed $destination/droppass"
)

main "$@"
