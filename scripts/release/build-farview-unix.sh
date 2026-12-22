#!/usr/bin/env bash
# Build and stage the pinned Farview app/host pair with its own compiler.
set -euo pipefail
source_dir="$(cd "${1:?pass the pinned Farview checkout}" && pwd)"
toolchain="$(cd "${2:?pass the pinned Farview Pion checkout}" && pwd)"
output="${3:?pass the helper staging directory}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
expected=38396b7426e28f1f82544e2375040858b3f35176
test "$(git -C "$source_dir" rev-parse HEAD)" = "$expected"
# The dependency pins belong to the exact Farview checkout, not Droppass.
. "$source_dir/tools/deps.env"
test "$(git -C "$toolchain" rev-parse HEAD)" = "$PION_REV"

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        platform=macos-arm64
        target=arm64_apple
        micromamba_platform=osx-arm64
        micromamba_checksum=c547639f5caf742236641c362746abb4a3505774753ecd08fe341643670c4c01
        ;;
    Linux-x86_64)
        platform=linux-x64
        target=amd64_sysv
        micromamba_platform=linux-64
        micromamba_checksum=701f39c06f8e6a670a0e186c8479b9e5c0502a2f0cda6cef65d83bdd2875e8bd
        ;;
    *) echo "Unsupported Farview Unix release host" >&2; exit 1 ;;
esac
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
mkdir -p "$output"
output="$(cd "$output" && pwd)"

# Farview pins a Pion revision before build-runtime.sh was introduced.
if [[ ! -x "$toolchain/out/pionc2" ]]; then
    mkdir -p "$toolchain/out"
    export CC=cc
    sh "$toolchain/scripts/build-qbe.sh" "$toolchain/out/qbe"
    cc -std=c11 -O2 -fPIC -fno-asynchronous-unwind-tables -c "$toolchain/runtime/pion_rt.c" -o "$stage/runtime.o"
    cc -std=c11 -O2 -fPIC -fno-asynchronous-unwind-tables -c "$toolchain/runtime/pion_cli.c" -o "$stage/cli.o"
    ar rcs "$toolchain/out/libpionrt.a" "$stage/runtime.o"
    ar rcs "$stage/libpionrt_cli.a" "$stage/runtime.o" "$stage/cli.o"
    gzip -dc "$toolchain/bootstrap/pionc-seed.ssa.gz" > "$stage/seed.ssa"
    "$toolchain/out/qbe" -t "$target" -o "$stage/seed.s" "$stage/seed.ssa"
    cc "$stage/seed.s" "$stage/libpionrt_cli.a" -lm -lpthread -o "$stage/pionc0"
    export PION_QBE="$toolchain/out/qbe"
    PION_RT_LIB="$stage/libpionrt_cli.a" PION_CACHE_DIR="$stage/cas1" "$stage/pionc0" \
        build -o "$stage/pionc1" "$toolchain/compiler/src/core" "$toolchain/compiler/src/cli/main.pion"
    PION_RT_LIB="$stage/libpionrt_cli.a" PION_CACHE_DIR="$stage/cas2" "$stage/pionc1" \
        build -o "$toolchain/out/pionc2" "$toolchain/compiler/src/core" "$toolchain/compiler/src/cli/main.pion"
fi
export PIONC="$toolchain/out/pionc2"
export PION_SRC="$toolchain"
export PION_QBE="$toolchain/out/qbe"
export PION_RT_LIB="$toolchain/out/libpionrt.a"
export CPATH="$toolchain/runtime"
export PION_CACHE_DIR="$source_dir/.pion-cas"

cd "$source_dir"
sh tools/deps_pion.sh
node_lock="$root/scripts/release/node-locks/$micromamba_platform.sha256"
node_lock_digest="$(shasum -a 256 "$node_lock" | cut -d ' ' -f 1)"
node_prefix=/nonexistent/droppass-prefix
node_pin="$NODE_WIN_VER $node_lock_digest $node_prefix"
if [[ ! -f deps/node/.version || "$(cat deps/node/.version)" != "$node_pin" ]]; then
    micromamba="$stage/micromamba"
    # The standalone release assets can be replaced. Use the original conda build.
    curl -fsSL "https://conda.anaconda.org/conda-forge/$micromamba_platform/micromamba-2.10.0-0.tar.bz2" \
        | tar -xjOf - bin/micromamba > "$micromamba"
    printf '%s  %s\n' "$micromamba_checksum" "$micromamba" | shasum -a 256 -c -
    chmod +x "$micromamba"
    export MAMBA_ROOT_PREFIX="$stage/mamba"
    mkdir "$stage/packages"
    explicit="$stage/node.explicit"
    printf '%s\n' '@EXPLICIT' > "$explicit"
    while read -r sha url; do
        archive="$stage/packages/${url##*/}"
        curl --proto '=https' --proto-redir '=https' -fsSL "$url" -o "$archive"
        printf '%s  %s\n' "$sha" "$archive" | shasum -a 256 -c -
        printf 'file://%s\n' "$archive" >> "$explicit"
    done < "$node_lock"
    # OpenSSL tolerates a missing configuration file (ENOENT). A prefix
    # pointing at a regular file or device would produce ENOTDIR instead.
    "$micromamba" create --offline -y -q -p "$stage/node" --file "$explicit" \
        --relocate-prefix "$node_prefix"
    test -f "$stage/node/include/node/node.h"
    # Clear the staging copy so dependencies removed from the lock cannot ship.
    rm -rf deps/node
    mkdir -p deps/node/include deps/node/lib
    cp -R "$stage/node/include/node" deps/node/include/
    node_packages=("$stage/packages/nodejs-${NODE_WIN_VER#v}-"*.conda)
    "$micromamba" package extract "${node_packages[0]}" "$stage/node-license"
    cp "$stage/node-license/info/licenses/LICENSE" deps/node/LICENSE
    if [[ "$platform" == macos-arm64 ]]; then
        cp -P "$stage/node/lib/"*.dylib deps/node/lib/
        ln -sfn libnode.137.dylib deps/node/lib/libnode.dylib
    else
        cp -P "$stage/node/lib/"*.so* deps/node/lib/
        ln -sfn libnode.so.137 deps/node/lib/libnode.so
    fi
    test -f deps/node/LICENSE
    printf '%s\n' "$node_pin" > deps/node/.version
fi

if [[ "$platform" == macos-arm64 ]]; then
    test "$NODE_WIN_VER" = v24.10.0
    for library in libv8_libplatform.a libv8_libbase.a libabseil.a; do
        if [[ ! -f "deps/node/lib/$library" ]]; then
            bash "$root/scripts/release/build-v8-platform-macos.sh" "$source_dir/.node-build" deps/node/lib
            break
        fi
    done
    python3 - pion/packages/js/pion.toml <<'PYTHON'
from pathlib import Path
import sys

manifest = Path(sys.argv[1])
text = manifest.read_text()
original = '[link.macos]\nobjects = ["../../../deps/curl-impersonate/libcurl-impersonate.a"]'
archives = ("libv8_libplatform.a", "libv8_libbase.a", "libabseil.a")
objects = ", ".join(f'"../../../deps/node/lib/{archive}"' for archive in archives)
patched = original[:-1] + ", " + objects + "]"
if patched not in text:
    if text.count(original) != 1:
        raise SystemExit("The pinned Farview macOS JS link declaration changed")
    manifest.write_text(text.replace(original, patched, 1))
PYTHON
fi

mkdir -p out
"$PIONC" build -o out/pion-host pion/cmd/host
"$PIONC" build -o out/pion-agent pion/cmd/agent
"$PIONC" build -o out/pion-app pion/cmd/app
FV_PREBUILT_DIR=out bash tools/package_pion.sh
mkdir "$stage/package"
tar -xzf "dist/farview-pion-$platform.tar.gz" -C "$stage/package"
cp -R "$stage/package/farview-pion-$platform/." "$output/"
install -m 755 out/pion-app "$output/pion-app"
cat > "$output/pion-host" <<'SH'
#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "$root/bin/host" "$@"
SH
chmod +x "$output/pion-host"
