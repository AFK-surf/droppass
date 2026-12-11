#!/usr/bin/env bash
# Bootstrap the compiler expected by the pinned Farview source.
set -euo pipefail
toolchain="$(cd "${1:?pass the Farview Pion checkout}" && pwd)"
mkdir -p "$toolchain/out"
test ! -f "$toolchain/out/pionc_win_s3.exe" || exit 0
runtime="$toolchain/runtime"
out="$toolchain/out"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
CC=gcc sh "$toolchain/scripts/build-qbe.sh" "$out/qbe.exe"
for source in pion_rt pion_cli; do
    gcc -std=c11 -O2 -fno-unwind-tables -fno-asynchronous-unwind-tables -fno-ident \
        -Wall -Wextra -Werror -c "$runtime/$source.c" -o "$stage/$source.o"
done
ar rcs "$stage/runtime.a" "$stage/pion_rt.o" "$stage/pion_cli.o"
gzip -dc "$toolchain/bootstrap/pionc-seed.ssa.gz" > "$stage/seed.ssa"
"$out/qbe.exe" -t amd64_win -o "$stage/seed.s" "$stage/seed.ssa"
gcc -Wa,-mbig-obj -c "$stage/seed.s" -o "$stage/seed.o"
gcc "$stage/seed.o" "$stage/runtime.a" -lm -lws2_32 -Wl,--stack,16777216 -o "$stage/seed.exe"
cd "$toolchain"
PION_QBE="$out/qbe.exe" PION_TARGET=amd64_win PION_CACHE_DIR="$stage/cas" \
    "$stage/seed.exe" build --emit-obj "$stage/pionc.o" compiler/src/core compiler/src/cli/main.pion
test -s "$stage/pionc.o"
gcc "$stage/pionc.o" "$stage/runtime.a" -lm -lws2_32 -Wl,--stack,16777216 -o "$out/pionc_win_s3.exe"
