#!/usr/bin/env bash
set -euo pipefail
fixture="$(mktemp -d)"
trap 'rm -rf "$fixture"' EXIT

# Pion's native package resolver looks for git.exe in the Windows PATH.
export PATH="/c/Program Files/Git/cmd:$PATH"
export PION_SRC="$(cygpath -am "$PION_SRC")"
export PION_QBE="$(cygpath -am "$PION_QBE")"
export PION_RT_LIB="$(cygpath -am "$PION_RT_LIB")"
pion="$(cygpath -u "$PIONC")"
export PIONC="$(cygpath -am "$PIONC")"
export PION_CACHE_DIR="$(cygpath -am "${PION_CACHE_DIR:-$fixture/pion-cas}")"
export DROPPASS_UCRT_PREFIX="$(cygpath -am "$MINGW_PREFIX")"
export DROPPASS_WINDOWS_FIXTURE="$(cygpath -am "$fixture")"

mkdir "$fixture/shared"
export DROPPASS_WINDOWS_SHARED_FIXTURE="$(cygpath -aw "$fixture/shared")"
MSYS2_ARG_CONV_EXCL='*' icacls.exe "$DROPPASS_WINDOWS_SHARED_FIXTURE" /grant '*S-1-1-0:(RX)'

export DROPPASS_WINDOWS_IPC_FIXTURE="$(cygpath -am "$fixture/ipc")"
"$pion" test packages/local_ipc --filter 'Windows local transport'
export DROPPASS_DATA_DIR="$(cygpath -am "$fixture/vault")"
export DROPPASS_E2E_CLI="$(cygpath -am "$fixture/droppass.exe")"
"$pion" build apps/cli -o "$DROPPASS_E2E_CLI"

# The Windows Invar host uses the MSVC SDK. Native validator branches can
# exercise it below the transport proof with the same installed SDK as Farview.
python="$(command -v python3)"
"$python" scripts/windows-vault-e2e.py
