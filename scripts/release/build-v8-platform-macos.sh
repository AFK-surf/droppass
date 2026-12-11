#!/usr/bin/env bash
# Conda's Darwin libnode does not export the V8 platform functions Farview uses.
# Link the same Node release's small platform archives into the Farview host.
set -euo pipefail
source="${1:?pass the Node source build directory}"
output="${2:?pass the Node library directory}"
version=24.10.0
checksum=fb9aa1938aa8d7b53e437184e4c5b26823db0afb5ac1cbfe6559176531e900e6
mkdir -p "$source" "$output"
source="$(cd "$source" && pwd)"
output="$(cd "$output" && pwd)"
archive="node-v$version.tar.gz"
cd "$source"
if [[ ! -f configure ]]; then
    curl -fsSL "https://nodejs.org/dist/v$version/$archive" -o "$archive"
    printf '%s  %s\n' "$checksum" "$archive" | shasum -a 256 -c -
    tar -xzf "$archive" --strip-components=1
fi

export CXXFLAGS="${CXXFLAGS:+$CXXFLAGS }-DBUILDING_V8_PLATFORM_SHARED=1"
./configure --shared --without-npm --without-corepack --with-intl=small-icu
make -s -C out BUILDTYPE=Release -j2 v8_libplatform v8_libbase abseil
for library in libv8_libplatform.a libv8_libbase.a libabseil.a; do
    install -m 644 "out/Release/$library" "$output/$library"
done
