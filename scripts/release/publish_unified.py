"""Publish and verify the stable desktop feeds before exposing the legacy release."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

from distribution import canonical_key, release_version


PUBLIC_KEY = "DROPPASS_ED25519_PUBLIC_KEY_B64"
SIGNING_SEED = "DROPPASS_ED25519_SIGNING_SEED_B64"
PION_SEED = "PION_RELEASE_ED25519_SEED"
RELEASE_TAG = "latest-stable"
MANIFEST_MAX_BYTES = 65536
REQUEST_TIMEOUT = 15
ERROR_BODY_BYTES = 160
READBACK_RETRY_DELAYS = (1.0, 2.0, 4.0, 8.0, 15.0)

# RFC 8410 PKCS#8 wraps the raw seed before handing it to Node's Ed25519 library.
DERIVE_PUBLIC_KEY = """
const {createPrivateKey, createPublicKey} = require('node:crypto');
const seed = require('node:fs').readFileSync(0);
const der = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]);
const jwk = createPublicKey(createPrivateKey({key: der, format: 'der', type: 'pkcs8'}))
  .export({format: 'jwk'});
process.stdout.write(Buffer.from(jwk.x, 'base64url').toString('base64'));
"""


def credentials(environment, *, required):
    public = environment.get(PUBLIC_KEY, "")
    seed = environment.get(SIGNING_SEED, "")
    if not public and not seed and not required:
        return None
    if not public or not seed:
        raise SystemExit(f"Both {PUBLIC_KEY} and {SIGNING_SEED} are required")
    canonical_key(public, 32, PUBLIC_KEY)
    raw_seed = canonical_key(seed, 32, SIGNING_SEED)
    derived = subprocess.run(
        ["node", "-e", DERIVE_PUBLIC_KEY], input=raw_seed, capture_output=True, check=True,
        env=without_seed(environment),
    ).stdout.decode()
    if derived != public:
        raise SystemExit("Ed25519 signing seed does not match the configured public key")
    return public, seed


def without_seed(environment):
    return {name: value for name, value in environment.items() if name not in (SIGNING_SEED, PION_SEED)}


def release_build(version):
    major, minor, patch = map(int, release_version(version).split("."))
    build = major * 1_000_000 + minor * 1_000 + patch
    if minor >= 1000 or patch >= 1000 or not 1 <= build <= 2147483647:
        raise SystemExit("Release version does not fit the monotonic build number")
    return build


def read_public_manifest(url):
    request = Request(url, headers={
        "User-Agent": "droppass-release/1.0",
        "Cache-Control": "no-cache",
    })
    try:
        response = urlopen(request, timeout=REQUEST_TIMEOUT)
    except HTTPError as error:
        response = error
    except URLError as error:
        raise SystemExit(f"{url}: {error.reason}") from None
    with response:
        status = response.getcode()
        if status == 404:
            return None
        if status != 200:
            preview = response.read(ERROR_BODY_BYTES)
            raise SystemExit(f"{url}: HTTP {status}: {preview!r}")
        body = response.read(MANIFEST_MAX_BYTES + 1)
        if len(body) > MANIFEST_MAX_BYTES:
            raise SystemExit(f"{url}: HTTP 200: unified manifest is too large")
        return body


def verified_manifest(verifier, public, target, url, body, scratch, environment):
    path = scratch / "public.json"
    path.write_bytes(body)
    result = subprocess.run(
        [str(verifier), public, target, str(path)], env=environment, capture_output=True, text=True,
    )
    if result.returncode != 0:
        raise SystemExit(f"{url}: unified manifest failed verification: {result.stderr.strip()}")
    return json.loads(result.stdout)


def publication_action(live, expected, url):
    if live is None:
        return "initial"
    if live["build"] < expected["build"]:
        return "update"
    if live == expected:
        return "skip"
    raise SystemExit(f"{url}: conflicting or newer live build {live['build']}")


def target_archives(version, include_macos):
    archives = {
        "linux-x64": "droppass-desktop-linux-x64.tar.gz",
        "windows-x64": "droppass-desktop-windows-x64.zip",
    }
    if include_macos:
        archives["macos-arm64"] = f"Droppass-{version}-macos-arm64.dmg"
    return archives


def ensure_release(repository, environment):
    result = subprocess.run(
        ["gh", "api", f"repos/{repository}/releases/tags/{RELEASE_TAG}"],
        capture_output=True, text=True, env=environment,
    )
    if result.returncode == 0:
        return
    if "(HTTP 404)" not in result.stderr:
        raise SystemExit(f"Could not read {RELEASE_TAG}: {result.stderr.strip()}")
    subprocess.run([
        "gh", "release", "create", RELEASE_TAG, "--repo", repository,
        "--prerelease", "--latest=false", "--title", "Droppass stable desktop updates",
        "--notes", "Signed desktop update feeds.",
    ], check=True, env=environment)


def verify_published_manifest(
    verifier, public, target, url, expected, scratch, environment,
    *, retry_delays=READBACK_RETRY_DELAYS, sleep=time.sleep,
):
    delays = tuple(retry_delays)
    for attempt in range(len(delays) + 1):
        body = read_public_manifest(url)
        if body is None:
            if attempt < len(delays):
                sleep(delays[attempt])
                continue
            raise SystemExit(
                f"{url}: public manifest still unavailable (HTTP 404) after {len(delays) + 1} attempts"
            )
        live = verified_manifest(verifier, public, target, url, body, scratch, environment)
        if live["build"] < expected["build"]:
            if attempt < len(delays):
                sleep(delays[attempt])
                continue
            raise SystemExit(
                f"{url}: public manifest still serving stale build {live['build']}, "
                f"expected {expected['build']} after {len(delays) + 1} attempts"
            )
        if live["build"] > expected["build"]:
            raise SystemExit(
                f"{url}: public manifest has newer build {live['build']}, "
                f"expected {expected['build']}"
            )
        if live != expected:
            raise SystemExit(
                f"{url}: public manifest does not match published build {expected['build']}"
            )
        return live


def publish(repository, version, assets, publisher, verifier, *, environment, public_base=None,
            retry_delays=READBACK_RETRY_DELAYS, sleep=time.sleep):
    public, seed = credentials(environment, required=True)
    safe_environment = without_seed(environment)
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise SystemExit("Expected a GitHub owner/repository")
    owner, repo = repository.split("/")
    if public_base is None:
        public_base = f"https://github.com/{repository}/releases/download/{RELEASE_TAG}"
    build = release_build(version)
    legacy = json.loads((assets / "latest.json").read_bytes())
    if legacy["version"] != version:
        raise SystemExit("The signed legacy release version differs from the tag")
    include_macos = "macos-arm64" in legacy["platforms"]
    archives = target_archives(version, include_macos)
    if set(legacy["platforms"]) != set(archives):
        raise SystemExit("Unexpected platform inventory in the tag assets")

    with tempfile.TemporaryDirectory(prefix="droppass-unified-") as temp:
        scratch = Path(temp)
        pending = []
        for target, basename in archives.items():
            archive = assets / basename
            with archive.open("rb") as data:
                digest = hashlib.file_digest(data, "sha256").hexdigest()
            size = archive.stat().st_size
            if size <= 0 or legacy["platforms"][target] != {"file": basename, "size": size, "sha256": digest}:
                raise SystemExit(f"{target}: packaged archive differs from the signed legacy manifest")
            expected = {
                "version": version, "build": build, "file": f"{target}-{build}-{basename}",
                "sha256": digest, "size": size,
            }
            url = f"{public_base}/latest-{target}.json"
            body = read_public_manifest(url)
            live = None if body is None else verified_manifest(verifier, public, target, url, body, scratch, safe_environment)
            action = publication_action(live, expected, url)
            if action == "skip":
                print(f"{target}: verified existing build {build}")
            else:
                pending.append((target, archive, url, expected, action))

        if pending:
            ensure_release(repository, safe_environment)
        config = scratch / "config.json"
        metadata = scratch / "build.json"
        for target, archive, url, expected, action in pending:
            os_name, arch = target.split("-")
            config.write_text(json.dumps({
                "backend": "github", "owner": owner, "repo": repo,
                "kind": target, "channel": "stable", "release_tag": RELEASE_TAG,
            }))
            metadata.write_text(json.dumps({"version": version, "build": build, "file": archive.name}))
            command = [str(publisher), "publish", str(config), os_name, arch, str(metadata),
                       "--expected-pubkey", public, "--archive", str(archive)]
            if action == "initial":
                command.append("--initial")
            subprocess.run(command, check=True, env={**safe_environment, PION_SEED: seed})
            verify_published_manifest(
                verifier, public, target, url, expected, scratch, safe_environment,
                retry_delays=retry_delays, sleep=sleep,
            )
            print(f"{target}: published and verified build {build}")


def main(args):
    match args:
        case ["check-credentials"]:
            credentials(os.environ, required=True)
        case ["publish", repository, tag, assets, publisher, verifier] if tag.startswith("v"):
            publish(repository, tag[1:], Path(assets), Path(publisher), Path(verifier), environment=os.environ)
        case _:
            raise SystemExit("Expected check-credentials or publish <repository> <tag> <assets> <publisher> <verifier>")


if __name__ == "__main__":
    main(sys.argv[1:])
