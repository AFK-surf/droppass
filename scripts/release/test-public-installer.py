"""Exercise the reviewed installer against signed release artifacts without publishing."""
import base64
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

assets = Path(sys.argv[1]).resolve()
root = "https://github.com/AFK-surf/droppass/releases"
native_platform = {("Darwin", "arm64"): "macos-arm64", ("Linux", "x86_64"): "linux-x64"}[
    (platform.system(), platform.machine())
]
verifier = f"droppass-release-verifier-{native_platform}"
archive = f"droppass-cli-{native_platform}.tar.gz"
installer_source = Path(sys.argv[2]).resolve()
production_key = os.environ["DROPPASS_PRODUCTION_PUBLIC_KEY_B64"]
dry_run_key = (assets / "dry-run-key.b64").read_text()
for key in (production_key, dry_run_key):
    decoded = base64.b64decode(key, validate=True)
    if len(decoded) != 2592 or base64.b64encode(decoded).decode() != key:
        raise SystemExit("Expected a canonical ML-DSA-87 public key")
if production_key == dry_run_key:
    raise SystemExit("The dry-run key must be independent of the production key")
installer = installer_source.read_text()
key_line = f"    public_key='{production_key}'"
if installer.splitlines().count(key_line) != 1:
    raise SystemExit("The public installer does not contain the configured production key")

with tempfile.TemporaryDirectory(prefix="droppass-installer-test-") as directory:
    scratch = Path(directory)
    installer_source = scratch / "install-with-dry-run-key.sh"
    installer_source.write_text(installer.replace(key_line, f"    public_key='{dry_run_key}'", 1))
    fake_curl = scratch / "curl"
    fake_curl.write_text("""#!/bin/sh
set -eu
: > "$DROPPASS_FIXTURE_CURL_MARKER"
while [ "$1" != "$DROPPASS_FIXTURE_ROOT" ] && [ "${1#"$DROPPASS_FIXTURE_ROOT"/}" = "$1" ]; do shift; done
url=$1
shift
[ "$1" = --output ]
relative=${url#"$DROPPASS_FIXTURE_ROOT"/}
if [ "${DROPPASS_FIXTURE_MACOS_MISSING:-}" = 1 ]; then
    [ "$relative" = latest/download/droppass-release-verifier-macos-arm64 ] || exit 1
    printf 404
    exit 22
fi
case "$relative" in
  "latest/download/$DROPPASS_FIXTURE_VERIFIER") ;;
  latest/download/latest.json|latest/download/latest.json.sig) ;;
  "download/$DROPPASS_FIXTURE_VERSION/$DROPPASS_FIXTURE_ARCHIVE") ;;
  *) echo "Unexpected artifact URL: $url" >&2; exit 1 ;;
esac
name=${relative##*/}
cp "$DROPPASS_FIXTURE_ASSETS/$name" "$2"
if [ "$name" = "$DROPPASS_FIXTURE_ALTER" ]; then printf X >> "$2"; fi
""")
    fake_curl.chmod(0o700)
    signed_version = json.loads((assets / "latest.json").read_text())["version"]
    env = dict(
        os.environ,
        PATH=f"{scratch}{os.pathsep}{os.environ['PATH']}",
        DROPPASS_FIXTURE_ROOT=root,
        DROPPASS_FIXTURE_VERSION=f"v{signed_version}",
        DROPPASS_FIXTURE_VERIFIER=verifier,
        DROPPASS_FIXTURE_ARCHIVE=archive,
        DROPPASS_FIXTURE_ASSETS=str(assets),
        DROPPASS_FIXTURE_CURL_MARKER=str(scratch / "curl-called"),
    )
    source = installer_source.read_bytes().rstrip()
    body, separator, call = source.rpartition(b"\n")
    assert separator and call == b'main "$@"', "Expected the only installer invocation at EOF"
    for prefix in (body, body[:len(body) // 2]):
        subprocess.run(
            ["bash"], input=prefix,
            env=dict(env, DROPPASS_INSTALL_DIR=str(scratch / "truncated"), DROPPASS_FIXTURE_ALTER=""),
            capture_output=True, check=False,
        )
        assert not (scratch / "curl-called").exists(), "A truncated script attempted a download"
        assert not (scratch / "truncated").exists(), "A truncated script created an install directory"
    print("truncated script: no download or install", flush=True)
    cases = {
        "authentic": ("", 0),
        "verifier": (verifier, 1),
        "manifest": ("latest.json", 1),
        "signature": ("latest.json.sig", 1),
        "archive": (archive, 1),
    }
    for name, (alter, expected) in cases.items():
        destination = scratch / name
        result = subprocess.run(
            ["bash", str(installer_source)],
            env=dict(env, DROPPASS_INSTALL_DIR=str(destination), DROPPASS_FIXTURE_ALTER=alter),
            check=False,
        )
        assert result.returncode == expected, (name, result.returncode)
        assert (destination / "droppass").exists() == (expected == 0), name
        print(f"{name}: {'installed' if expected == 0 else 'rejected'}", flush=True)
    fake_uname = scratch / "uname"
    fake_uname.write_text('#!/bin/sh\ncase "$1" in -s) echo Darwin ;; -m) echo arm64 ;; *) exit 1 ;; esac\n')
    fake_uname.chmod(0o700)
    destination = scratch / "macos-omitted"
    omitted = subprocess.run(
        ["bash", str(installer_source)], capture_output=True, text=True,
        env=dict(env, DROPPASS_INSTALL_DIR=str(destination), DROPPASS_FIXTURE_MACOS_MISSING="1"),
        check=False,
    )
    assert omitted.returncode == 1 and "Droppass for macOS is coming soon." in omitted.stderr
    assert not destination.exists()
    print("macOS omitted: availability message, no install", flush=True)
