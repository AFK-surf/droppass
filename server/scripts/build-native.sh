#!/usr/bin/env bash
# Build one executable with the pinned beamc and static OTP NIFs.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export ERL_COMPILER_OPTIONS=deterministic LC_ALL=C
export BEAMC_CACHE_DIR="${BEAMC_CACHE_DIR:-$HOME/.cache/open-loop/beamc-v2026.12.10}"
out="${DROPPASS_OUT:-$root/build/native/droppass-server}"
mkdir -p "$(dirname "$out")" "$root/build"
scratch="$(mktemp -d "$root/build/native-work.XXXXXXXX")"
trap 'rm -rf "$scratch"' EXIT

"$root/scripts/fetch-beamc.sh"
if [[ -z "${DROPPASS_LIBCRYPTO:-}" && -z "${OPEN_LOOP_OPENSSL_INCLUDE:-}" ]]; then
  openssl_dir="$("$root/scripts/fetch-openssl.sh")"
  libcrypto="$openssl_dir/lib/libcrypto.a"
  export OPEN_LOOP_OPENSSL_INCLUDE="$openssl_dir/include"
else
  libcrypto="${DROPPASS_LIBCRYPTO:-$("${CC:-cc}" -print-file-name=libcrypto.a)}"
fi
test -f "$libcrypto"
(cd "$root" && gleam export erlang-shipment)
"$root/scripts/build-static-nifs.sh" "$scratch/nifs"
escript "$root/release.escript" "$root/build/erlang-shipment" "$scratch/nifs/beams" "$scratch/release"

link_extra=(--link-extra "$libcrypto")
undefined="$(nm -u "$libcrypto" 2>/dev/null || true)"
for pair in ZSTD_:zstd deflate:z BrotliEncoder:brotlienc BrotliDecoder:brotlidec Brotli:brotlicommon jent_:jitterentropy; do
  if grep -q " U ${pair%%:*}" <<< "$undefined"; then
    library="$("${CC:-cc}" -print-file-name="lib${pair#*:}.a")"
    if [[ ! -f "$library" ]]; then
      echo "Missing static OpenSSL dependency: lib${pair#*:}.a" >&2
      exit 1
    fi
    link_extra+=(--link-extra "$library")
  fi
done

inputs=()
while IFS= read -r input; do inputs+=("$input"); done < "$scratch/release/inputs.txt"
"$BEAMC_CACHE_DIR/bin/beamc" --emit exe --entry droppass_boot:main/1 \
  --tree-shake --keep-module "$(cat "$scratch/release/keep.txt")" \
  --link-extra "$scratch/nifs/libopen_loop_nifs.a" "${link_extra[@]}" \
  --cache-dir "${BEAMC_OBJECT_CACHE:-$root/build/beamc-cache}" \
  -o "$out" "${inputs[@]}"
