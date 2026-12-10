#!/usr/bin/env bash
# Linux seed to stage 2, following Invar's pinned Linux bootstrap.
set -euo pipefail

source_dir="$(cd "${1:?pass the Pion checkout}" && pwd)"
out="$source_dir/out"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$out"

sh "$source_dir/scripts/build-qbe.sh" "$out/qbe" &
qbe_pid=$!
sh "$source_dir/scripts/build-runtime.sh" --out-dir "$out" --cli &
runtime_pid=$!
gzip -dc "$source_dir/bootstrap/pionc-seed.ssa.gz" > "$scratch/seed.ssa" &
seed_pid=$!

result=0
wait "$qbe_pid" || result=1
wait "$runtime_pid" || result=1
wait "$seed_pid" || result=1
if [ "$result" -ne 0 ]; then
  exit "$result"
fi

"$out/qbe" -t amd64_sysv --obj -o "$scratch/pionc0.o" "$scratch/seed.ssa"
cc "$scratch/pionc0.o" "$out/libpionrt_cli.a" -lm -lpthread -o "$scratch/pionc0"

export PION_QBE="$out/qbe"
export PION_RT_LIB="$out/libpionrt_cli.a"
export PION_NO_FAST_LD=1
compiler="$source_dir/compiler/src"
PION_CACHE_DIR="$scratch/cas_s1" "$scratch/pionc0" build -o "$scratch/pionc1" "$compiler/core" "$compiler/cli"
PION_CACHE_DIR="$scratch/cas_s2" "$scratch/pionc1" build -o "$out/pionc2" "$compiler/core" "$compiler/cli"
