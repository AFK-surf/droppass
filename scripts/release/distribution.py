"""Prepare a release's public download configuration and update manifest."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit


def https_base(setting):
    base = os.environ.get(setting, "").rstrip("/")
    if not base:
        return ""
    url = urlsplit(base)
    if (
        url.scheme != "https"
        or not url.hostname
        or not re.fullmatch(r"https://[A-Za-z0-9._:/~-]+", base)
    ):
        raise SystemExit(f"{setting} must be an HTTPS asset directory")
    return base


def download_base():
    return https_base("DROPPASS_DOWNLOAD_BASE")


def installer_base():
    return https_base("DROPPASS_INSTALL_BASE")


def write_release_key():
    encoded = os.environ.get("DROPPASS_RELEASE_PUBLIC_KEY_B64", "")
    try:
        key = base64.b64decode(encoded, validate=True)
    except ValueError:
        raise SystemExit("Invalid DROPPASS_RELEASE_PUBLIC_KEY_B64") from None
    if len(key) != 2592 or base64.b64encode(key).decode() != encoded:
        raise SystemExit("DROPPASS_RELEASE_PUBLIC_KEY_B64 must be a canonical ML-DSA-87 public key")
    source = Path(__file__).resolve().parents[2] / "packages/core/src/release_key.pion"
    source.write_text(f'let RELEASE_PUBLIC_KEY_BASE64 : String = "{encoded}"\n')


def release_version(value):
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)", value):
        raise SystemExit("Expected a stable release version in MAJOR.MINOR.PATCH format")
    return value


def digest(path):
    with path.open("rb") as archive:
        return hashlib.file_digest(archive, "sha256").hexdigest()


def manifest(directory, version):
    files = {
        "macos-arm64": f"Droppass-{version}-macos-arm64.dmg",
        "linux-x64": "droppass-desktop-linux-x64.tar.gz",
        "windows-x64": "droppass-desktop-windows-x64.zip",
    }
    cli_archives = {
        "MACOS": "droppass-cli-macos-arm64.tar.gz",
        "LINUX": "droppass-cli-linux-x64.tar.gz",
        "WINDOWS": "droppass-cli-windows-x64.zip",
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
    platforms = {platform: archives[name] for platform, name in files.items()}
    (directory / "latest.json").write_text(
        json.dumps({"version": version, "platforms": platforms, "archives": archives}, indent=2) + "\n"
    )
    replacements = {f"@DROPPASS_CLI_{platform}_SHA256@": archives[name]["sha256"]
                    for platform, name in cli_archives.items()}
    replacements["@DROPPASS_DOWNLOAD_BASE@"] = download_base()
    root = Path(__file__).resolve().parents[2]
    for name in ("install.sh", "install.ps1"):
        script = (root / name).read_text()
        for marker, value in replacements.items():
            script = script.replace(marker, value)
        (directory / name).write_text(script)


def main(args):
    match args:
        case ["base"]:
            print(download_base())
        case ["installer-base"]:
            archive_source, bootstrap_source = download_base(), installer_base()
            if bootstrap_source and (not archive_source or urlsplit(archive_source).hostname == urlsplit(bootstrap_source).hostname):
                raise SystemExit("DROPPASS_INSTALL_BASE must use a separately trusted hostname")
            print(bootstrap_source)
        case ["release-key"]:
            write_release_key()
        case ["desktop", version, output]:
            Path(output).write_text(json.dumps({
                "version": release_version(version), "downloadBase": download_base()
            }) + "\n")
        case ["manifest", version, directory]:
            if not download_base() or not installer_base():
                raise SystemExit("Set DROPPASS_DOWNLOAD_BASE and DROPPASS_INSTALL_BASE before publishing")
            if urlsplit(download_base()).hostname == urlsplit(installer_base()).hostname:
                raise SystemExit("DROPPASS_INSTALL_BASE must use a separately trusted hostname")
            manifest(Path(directory), release_version(version))
        case _:
            raise SystemExit("Expected base, installer-base, release-key, desktop or manifest")


if __name__ == "__main__":
    main(sys.argv[1:])
