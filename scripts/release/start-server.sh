#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${DROPPASS_STORAGE:?Set DROPPASS_STORAGE to the S3 or R2 bucket and optional prefix}"
export DROPPASS_WEB_ROOT="${DROPPASS_WEB_ROOT:-$root/web}"
test -r "$DROPPASS_WEB_ROOT/index.html"
exec "$root/droppass-server"
