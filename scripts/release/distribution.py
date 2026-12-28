"""Prepare a release's public download configuration and update manifest."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import sys


RELEASE_BASE = "https://github.com/AFK-surf/droppass/releases"
INSTALL_BASE = "https://raw.githubusercontent.com/AFK-surf/droppass/main"


def canonical_key(encoded, size, name):
    try:
        key = base64.b64decode(encoded, validate=True)
    except ValueError:
        raise SystemExit(f"Invalid {name}") from None
    if len(key) != size or base64.b64encode(key).decode() != encoded:
        raise SystemExit(f"{name} must be canonical Base64 for {size} bytes")
    return key


def write_release_key():
    legacy = os.environ.get("DROPPASS_RELEASE_PUBLIC_KEY_B64", "")
    canonical_key(legacy, 2592, "DROPPASS_RELEASE_PUBLIC_KEY_B64")
    unified = os.environ.get("DROPPASS_ED25519_PUBLIC_KEY_B64", "")
    if unified or (os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF_TYPE") == "tag"):
        canonical_key(unified, 32, "DROPPASS_ED25519_PUBLIC_KEY_B64")
    source = Path(__file__).resolve().parents[2] / "packages/core/src/release_key.pion"
    source.write_text(
        f'let RELEASE_PUBLIC_KEY_BASE64 : String = "{legacy}"\n'
        f'pub let RELEASE_ED25519_PUBLIC_KEY_BASE64 : String = "{unified}"\n'
    )


def release_version(value):
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)", value):
        raise SystemExit("Expected a stable release version in MAJOR.MINOR.PATCH format")
    return value


def version_tuple(tag):
    if not tag.startswith("v"):
        raise SystemExit("Expected a vMAJOR.MINOR.PATCH tag")
    return tuple(map(int, release_version(tag[1:]).split(".")))


def digest(path):
    with path.open("rb") as archive:
        return hashlib.file_digest(archive, "sha256").hexdigest()


def manifest(directory, version):
    files = {
        "macos-arm64": f"Droppass-{version}-macos-arm64.dmg",
        "linux-x64": "droppass-desktop-linux-x64.tar.gz",
        "windows-x64": "droppass-desktop-windows-x64.zip",
    }
    archives = {}
    for archive in sorted(directory.iterdir()):
        if not archive.name.endswith((".tar.gz", ".zip", ".dmg")):
            continue
        name = archive.name
        size = archive.stat().st_size
        if size == 0:
            raise SystemExit(f"Release asset is empty: {name}")
        archives[name] = {"file": name, "sha256": digest(archive), "size": size}
    if os.environ.get("DROPPASS_RELEASE_MACOS") == "false":
        if any("macos" in asset.name for asset in directory.iterdir()):
            raise SystemExit("Unexpected macOS archive while macOS is disabled")
        del files["macos-arm64"]
    platforms = {platform: archives[name] for platform, name in files.items()}
    (directory / "latest.json").write_text(
        json.dumps({"version": version, "platforms": platforms, "archives": archives}, indent=2) + "\n"
    )


def main(args):
    match args:
        case ["installer-base"]:
            print(INSTALL_BASE)
        case ["release-key"]:
            write_release_key()
        case ["desktop", version, output]:
            Path(output).write_text(json.dumps({
                "version": release_version(version), "downloadBase": RELEASE_BASE
            }) + "\n")
        case ["newer", candidate, current]:
            candidate_version = version_tuple(candidate)
            print("true" if not current or candidate_version > version_tuple(current) else "false")
        case ["manifest", version, directory]:
            manifest(Path(directory), release_version(version))
        case _:
            raise SystemExit("Expected installer-base, release-key, desktop, newer or manifest")


if __name__ == "__main__":
    main(sys.argv[1:])
