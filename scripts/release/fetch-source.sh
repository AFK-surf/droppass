#!/usr/bin/env bash
set -euo pipefail
repo="${1:?pass owner/repository}"
revision="${2:?pass the full source revision}"
destination="${3:?pass a destination}"
git init -q "$destination"
git -C "$destination" fetch -q --depth=1 "https://github.com/$repo.git" "$revision"
git -C "$destination" checkout -q --detach FETCH_HEAD
test "$(git -C "$destination" rev-parse HEAD)" = "$revision"
