#!/usr/bin/env bash
# Match the Linux release tools even when the runner has its own versions.
set -euo pipefail
out="${1:?pass the tools directory}"
mkdir -p "$out"
cd "$out"
curl -fsSL https://github.com/WebAssembly/binaryen/releases/download/version_123/binaryen-version_123-x86_64-linux.tar.gz -o binaryen.tar.gz
echo 'e959f2170af4c20c552e9de3a0253704d6a9d2766e8fdb88e4d6ac4bae9388fe  binaryen.tar.gz' | sha256sum -c -
tar -xzf binaryen.tar.gz --strip-components=2 binaryen-version_123/bin/wasm-opt
curl -fsSL https://registry.npmjs.org/@esbuild/linux-x64/-/linux-x64-0.25.12.tgz -o esbuild.tgz
echo 'f7efc127658a108dcda9d4210b01804ee8f5d6b3acbd6d63f20aa51d3b50bd5f  esbuild.tgz' | sha256sum -c -
tar -xzf esbuild.tgz --strip-components=2 package/bin/esbuild
./wasm-opt --version
./esbuild --version
