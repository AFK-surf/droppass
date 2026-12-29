#!/usr/bin/env bash
# Build the pinned compiler once for both the MSVC helper and UCRT64 clients.
set -euo pipefail
cd "${1:?pass the Pion checkout}"
out="$PWD/out"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$out"

export CC=gcc
export PION_QBE="$out/qbe.exe"
sh scripts/build-qbe.sh "$PION_QBE"
sh scripts/build-runtime.sh --out-dir "$out" --cli --simd
gzip -dc bootstrap/pionc-seed.ssa.gz > "$tmp/seed.ssa"
"$PION_QBE" -t amd64_win --obj -o "$tmp/seed.o" "$tmp/seed.ssa"
gcc "$tmp/seed.o" "$out/libpionrt_simd.a" "$out/libpionrt_cli.a" \
    -lm -lws2_32 -Wl,--stack,16777216 -o "$tmp/seed.exe"

# Require a self-hosting fixed point, with independent caches for each stage.
# Compile stage1 with the checked-in seed first so the comparison is between two
# builds emitted by the pinned compiler source (stage2 vs stage3).
export PION_RT_LIB="$out/libpionrt_cli.a"
PION_NO_PROVENANCE=1 PION_CACHE_DIR="$tmp/cas1" "$tmp/seed.exe" build \
    -o "$tmp/stage1.exe" compiler/src/core compiler/src/cli
PION_NO_PROVENANCE=1 PION_CACHE_DIR="$tmp/cas2" "$tmp/stage1.exe" build \
    --emit-ssa "$tmp/stage2.ssa" -o "$tmp/stage2.exe" compiler/src/core compiler/src/cli
PION_NO_PROVENANCE=1 PION_CACHE_DIR="$tmp/cas3" "$tmp/stage2.exe" build \
    --emit-ssa "$tmp/stage3.ssa" -o "$out/pionc_win.exe" compiler/src/core compiler/src/cli
cmp "$tmp/stage2.ssa" "$tmp/stage3.ssa"
export PION_RT_LIB="$out/libpionrt.a"
export PION_CACHE_DIR="$tmp/smoke"
"$out/pionc_win.exe" --version
test "$("$out/pionc_win.exe" run tests/e2e/hello.pion | tr -d '\r')" = 'hello pion'
python3 scripts/test-repro.py "$out/pionc_win.exe"
