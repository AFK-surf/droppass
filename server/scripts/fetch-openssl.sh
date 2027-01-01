#!/usr/bin/env bash
# Fetch and build pinned static OpenSSL 3.5+ (libcrypto.a + headers), SHA-256 verified and cached.
set -euo pipefail

VERSION=3.5.10
SHA256=809c73022dfbda5dc7c6c6908cb838d59cbbace61c02f4e6b5cbf0b3c456ca03
URL="https://github.com/openssl/openssl/releases/download/openssl-$VERSION/openssl-$VERSION.tar.gz"
DEST="${OPEN_LOOP_OPENSSL_DIR:-$HOME/.cache/open-loop/openssl-$VERSION}"
CONFIGURE_FLAGS=(no-shared no-apps no-docs no-tests no-quic --openssldir=/etc/ssl --libdir=lib)
MARKER="$VERSION $SHA256 $(uname -s)-$(uname -m) ${CONFIGURE_FLAGS[*]}"

if [ -f "$DEST/.complete" ] && [ "$(cat "$DEST/.complete")" = "$MARKER" ] \
  && [ -f "$DEST/lib/libcrypto.a" ] && [ -f "$DEST/include/openssl/opensslv.h" ]; then
  echo "$DEST"
  exit 0
fi

sha256() {
  if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64
}

mkdir -p "$(dirname "$DEST")"
tmp="$(mktemp -d "$(dirname "$DEST")/.openssl.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT

curl --fail --silent --show-error --location --retry 5 --retry-all-errors \
  --connect-timeout 10 --speed-limit 10000 --speed-time 10 -o "$tmp/openssl.tar.gz" "$URL"
got="$(sha256 "$tmp/openssl.tar.gz")"
if [ "$got" != "$SHA256" ]; then
  echo "fetch-openssl: openssl-$VERSION.tar.gz has sha256 $got, want $SHA256" >&2
  exit 1
fi

mkdir -p "$tmp/src" "$tmp/install"
tar -xzf "$tmp/openssl.tar.gz" -C "$tmp/src" --strip-components 1
jobs="${OPEN_LOOP_BUILD_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || nproc 2>/dev/null || echo 4)}"
(
  cd "$tmp/src"
  ./config "${CONFIGURE_FLAGS[@]}" --prefix="$tmp/install" >&2
  make -j"$jobs" build_libs >&2
  make install_dev >&2
)
test -f "$tmp/install/lib/libcrypto.a"
test -f "$tmp/install/include/openssl/opensslv.h"
echo "$MARKER" > "$tmp/install/.complete"
rm -rf "$DEST"
mv "$tmp/install" "$DEST"
echo "$DEST"
