"""Emit Droppass bundle and keychain metadata authorized by its profile."""
import fnmatch
import plistlib
import sys
from pathlib import Path

info, version, *signing = sys.argv[1:]
bundle = "ai.droppass.vault"
with Path(info).open("wb") as stream:
    plistlib.dump({
        "CFBundleExecutable": "droppass-vault",
        "CFBundleDisplayName": "Droppass",
        "CFBundleIdentifier": bundle,
        "CFBundleName": "Droppass",
        "CFBundlePackageType": "APPL",
        "CFBundleShortVersionString": version.split("-", 1)[0],
        "CFBundleVersion": version.split("-", 1)[0],
        "NSHighResolutionCapable": True,
    }, stream)
if not signing:
    sys.exit(0)

entitlements, profile = signing
with Path(profile).open("rb") as stream:
    authorization = plistlib.load(stream)["Entitlements"]

team = authorization["com.apple.developer.team-identifier"]
if team != "D9AAN3VJK8":
    raise SystemExit("The provisioning profile must belong to AFK AI")
app_id = f"{team}.{bundle}"
if not fnmatch.fnmatchcase(app_id, authorization["com.apple.application-identifier"]):
    raise SystemExit("The provisioning profile does not authorize the Droppass app identifier")
if not any(fnmatch.fnmatchcase(app_id, pattern) for pattern in authorization.get("keychain-access-groups", [])):
    raise SystemExit("The provisioning profile does not authorize the Droppass keychain group")

with Path(entitlements).open("wb") as stream:
    plistlib.dump({
        "com.apple.application-identifier": app_id,
        "com.apple.developer.team-identifier": team,
        "keychain-access-groups": [app_id],
    }, stream)
