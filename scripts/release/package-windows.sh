#!/usr/bin/env bash
set -euo pipefail
export PATH="/c/Program Files/Git/cmd:$PATH"
toolchain="$(cd "${1:?pass the Pion checkout}" && pwd)"
helper="$(cd "${2:?pass the staged Farview bundle}" && pwd)"
output="${3:?pass the release output directory}"
fixture="$(mktemp -d)"
trap 'rm -rf "$fixture"' EXIT
mkdir -p "$output"
PION_SRC="$(cygpath -am "$toolchain")"
export PION_QBE="$PION_SRC/out/qbe.exe"
export PION_RT_LIB="$PION_SRC/out/libpionrt.a"
export PIONC="$PION_SRC/out/pionc_win.exe"
PION_CACHE_DIR="$(cygpath -am "$fixture/pion-cas")"
DROPPASS_UCRT_PREFIX="$(cygpath -am "$MINGW_PREFIX")"
DROPPASS_WINDOWS_FIXTURE="$(cygpath -am "$fixture")"
DROPPASS_WINDOWS_HELPER_DIR="$(cygpath -am "$helper")"
DROPPASS_WINDOWS_OUTPUT="$(cygpath -am "$output")"
DROPPASS_VERSION="$(sed -n 's/^version = "\(.*\)"/\1/p' apps/vault/pion.toml)"
if [[ "${GITHUB_REF_TYPE:-}" == tag ]]; then
    DROPPASS_VERSION="${GITHUB_REF_NAME#v}"
fi
export PION_SRC PION_CACHE_DIR DROPPASS_UCRT_PREFIX DROPPASS_WINDOWS_FIXTURE
export DROPPASS_WINDOWS_HELPER_DIR DROPPASS_WINDOWS_OUTPUT DROPPASS_VERSION
bash scripts/release/package-cli.sh "$output"
python3 scripts/windows-vault-e2e.py
