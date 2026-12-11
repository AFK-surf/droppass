#!/usr/bin/env bash
set -euo pipefail

assets="${1:?pass the release assets directory}"
public_key="${2:?pass the release verification public key}"
cd "$assets"
verifier=droppass-release-verifier-linux-x64
archive=droppass-cli-linux-x64.tar.gz
chmod 700 "$verifier"
asset=$("./$verifier" "$public_key" latest.json latest.json.sig "$archive")
read -r _ digest <<< "$asset"
printf '%s  %s\n' "$digest" "$archive" | sha256sum --check
