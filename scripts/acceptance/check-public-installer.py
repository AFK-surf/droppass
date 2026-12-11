"""Exercise the reviewed installer against signed release artifacts without publishing."""
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

assets = Path(sys.argv[1]).resolve()
root = "https://github.com/AFK-surf/droppass-releases/releases"
verifier_tag = "v0.1.0"
native_platform = {("Darwin", "arm64"): "macos-arm64", ("Linux", "x86_64"): "linux-x64"}[
    (platform.system(), platform.machine())
]
verifier = f"droppass-release-verifier-{native_platform}"
archive = f"droppass-cli-{native_platform}.tar.gz"
installer_source = Path("droppass-releases/install.sh")
installer = installer_source.read_text()
for target, marker in [("macos-arm64", "MACOS"), ("linux-x64", "LINUX")]:
    digest = hashlib.sha256((assets / f"droppass-release-verifier-{target}").read_bytes()).hexdigest()
    placeholder = f"@VERIFIER_{marker}_SHA256@"
    if placeholder in installer:
        installer = installer.replace(placeholder, digest)
    elif f"{target}; verifier_sha='{digest}'" not in installer:
        raise SystemExit(f"Bootstrap digest differs for {target}")
installer_source.write_text(installer)

with tempfile.TemporaryDirectory(prefix="droppass-installer-test-") as directory:
    scratch = Path(directory)
    fake_curl = scratch / "curl"
    fake_curl.write_text("""#!/bin/sh
set -eu
while [ "$1" != "$DROPPASS_FIXTURE_ROOT" ] && [ "${1#"$DROPPASS_FIXTURE_ROOT"/}" = "$1" ]; do shift; done
url=$1
shift
[ "$1" = --output ]
relative=${url#"$DROPPASS_FIXTURE_ROOT"/}
case "$relative" in
  "download/$DROPPASS_FIXTURE_TAG/$DROPPASS_FIXTURE_VERIFIER") ;;
  latest/download/latest.json|latest/download/latest.json.sig) ;;
  "download/$DROPPASS_FIXTURE_VERSION/$DROPPASS_FIXTURE_ARCHIVE") ;;
  *) echo "Unexpected artifact URL: $url" >&2; exit 1 ;;
esac
name=${relative##*/}
cp "$DROPPASS_FIXTURE_ASSETS/$name" "$2"
if [ "$name" = "$DROPPASS_FIXTURE_ALTER" ]; then printf X >> "$2"; fi
""")
    fake_curl.chmod(0o700)
    import json
    signed_version = json.loads((assets / "latest.json").read_text())["version"]
    env = dict(
        os.environ,
        PATH=f"{scratch}{os.pathsep}{os.environ['PATH']}",
        DROPPASS_FIXTURE_ROOT=root,
        DROPPASS_FIXTURE_TAG=verifier_tag,
        DROPPASS_FIXTURE_VERSION=f"v{signed_version}",
        DROPPASS_FIXTURE_VERIFIER=verifier,
        DROPPASS_FIXTURE_ARCHIVE=archive,
        DROPPASS_FIXTURE_ASSETS=str(assets),
    )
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
