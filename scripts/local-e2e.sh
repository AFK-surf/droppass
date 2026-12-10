#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
fixture="$(mktemp -d /tmp/droppass-e2e.XXXXXXXX)"
trap 'rm -rf "$fixture"' EXIT
cd "$root"
export DROPPASS_DATA_DIR="$fixture"
export DROPPASS_E2E_CLI="$fixture/droppass"
"${PIONC:-pionc}" build apps/cli -o "$DROPPASS_E2E_CLI"
"${PIONC:-pionc}" test apps/vault --filter 'native CLI to Invar approval and SQLite vault'
