import base64
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Thread
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import publish_unified as release


SEED = bytes(range(32))
SIGNED_FIXTURE = """
const {createPrivateKey, createPublicKey, sign} = require('node:crypto');
const {seed, payload} = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
const der = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), Buffer.from(seed, 'base64')]);
const key = createPrivateKey({key: der, format: 'der', type: 'pkcs8'});
const raw = createPublicKey(key).export({format: 'jwk'}).x;
process.stdout.write(JSON.stringify([Buffer.from(raw, 'base64url').toString('base64'),
                                    sign(null, Buffer.from(payload), key).toString('base64')]));
"""


def signed_payload(fields):
    payload = json.dumps(fields, sort_keys=True, separators=(",", ":"))
    encoded_seed = base64.b64encode(SEED).decode()
    public, signature = json.loads(subprocess.check_output(
        ["node", "-e", SIGNED_FIXTURE], input=json.dumps({"seed": encoded_seed, "payload": payload}),
        text=True,
    ))
    root = {name: fields[name] for name in ("version", "file", "size", "sha256") if name in fields}
    root["versionCode"] = fields.get("build", 0)
    root["signed"] = {
        "key": hashlib.sha256(base64.b64decode(public)).hexdigest()[:16],
        "release": base64.b64encode(payload.encode()).decode(),
        "signature": signature,
    }
    return public, encoded_seed, root


class PublishUnifiedTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.assets = Path(scratch.name)
        self.version = "0.1.10"
        self.build = release.release_build(self.version)
        self.verifier = Path(os.environ["DROPPASS_UNIFIED_VERIFIER"]).resolve()
        self.archives = release.target_archives(self.version, False)
        platforms = {}
        self.expected = {}
        for target, name in self.archives.items():
            archive = target.encode()
            (self.assets / name).write_bytes(archive)
            sha256 = hashlib.sha256(archive).hexdigest()
            platforms[target] = {"file": name, "size": len(archive), "sha256": sha256}
            self.expected[target] = {
                "version": self.version, "build": self.build, "file": f"{target}-{self.build}-{name}",
                "sha256": sha256, "size": len(archive),
            }
        (self.assets / "latest.json").write_text(json.dumps({"version": self.version, "platforms": platforms}))
        (self.assets / "latest.json.sig").write_bytes(b"legacy fixture")
        public, seed, _ = signed_payload({})
        self.environment = {**os.environ, release.PUBLIC_KEY: public, release.SIGNING_SEED: seed}
        self.responses = {}
        self.requests = []
        client = self

        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):
                client.requests.append((self.path, self.headers.get("User-Agent"), self.headers.get("Cache-Control")))
                status, body = client.responses.get(self.path, (404, b""))
                self.send_response(status)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *args):
                pass

        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
        thread.start()
        self.addCleanup(server.server_close)
        self.addCleanup(thread.join)
        self.addCleanup(server.shutdown)
        self.base = f"http://127.0.0.1:{server.server_port}"

    def signed_feed(self, target, *, changes=None, tampered=False):
        signed = {**self.expected[target], "kind": target, "channel": "stable", **(changes or {})}
        _, _, outer = signed_payload(signed)
        if tampered:
            outer["signed"]["signature"] = base64.b64encode(bytes(64)).decode()
        return json.dumps(outer).encode()

    def publish(self, **kwargs):
        release.publish("example/droppass", self.version, self.assets, Path("pion-release"),
                        self.verifier, environment=self.environment, public_base=self.base, **kwargs)

    def test_probe_headers_and_http_error_preview(self):
        self.responses["/failure"] = (503, b"x" * 160 + b"private-tail")
        with self.assertRaises(SystemExit) as caught:
            release.read_public_manifest(self.base + "/failure")
        self.assertEqual(str(caught.exception), f"{self.base}/failure: HTTP 503: {(b'x' * 160)!r}")
        self.assertEqual(self.requests, [("/failure", "droppass-release/1.0", "no-cache")])

    def test_half_configured_wrong_length_or_mismatched_keys_fail_before_network(self):
        for settings in (
            {release.PUBLIC_KEY: self.environment[release.PUBLIC_KEY]},
            {release.SIGNING_SEED: self.environment[release.SIGNING_SEED]},
            {release.PUBLIC_KEY: "AAAA", release.SIGNING_SEED: self.environment[release.SIGNING_SEED]},
            {release.PUBLIC_KEY: base64.b64encode(bytes(32)).decode(),
             release.SIGNING_SEED: self.environment[release.SIGNING_SEED]},
        ):
            with self.subTest(settings=list(settings)), patch.dict(self.environment, {**release.without_seed(os.environ), **settings}, clear=True):
                with self.assertRaises(SystemExit):
                    self.publish()
        self.assertEqual(self.requests, [])

    def test_matching_signed_builds_are_skipped_and_legacy_files_stay_intact(self):
        self.responses = {f"/latest-{target}.json": (200, self.signed_feed(target)) for target in self.archives}
        before = (self.assets / "latest.json").read_bytes()
        with patch.object(release, "ensure_release") as ensure:
            self.publish()
        ensure.assert_not_called()
        self.assertEqual(len(self.requests), 2)
        self.assertEqual((self.assets / "latest.json").read_bytes(), before)
        self.assertEqual((self.assets / "latest.json.sig").read_bytes(), b"legacy fixture")

    def test_same_build_foreign_invalid_or_expiring_manifest_blocks_all_publication(self):
        target = "windows-x64"
        variants = [
            self.signed_feed(target, tampered=True),
            self.signed_feed(target, changes={"size": 900}),
            self.signed_feed(target, changes={"expires_at": 0}),
            self.signed_feed(target, changes={"build": 1011, "file": "windows-x64-1011-foreign.zip"}),
            self.signed_feed(target, changes={"kind": "linux-x64"}),
        ]
        with patch.object(release, "ensure_release") as ensure:
            for variant in variants:
                with self.subTest(feed=variant), self.assertRaises(SystemExit):
                    self.responses[f"/latest-{target}.json"] = (200, variant)
                    self.publish()
        ensure.assert_not_called()
        self.assertEqual(len(self.requests), 2 * len(variants))

    def test_probes_and_publishes_each_platform_with_its_own_initial_flag(self):
        self.responses["/latest-windows-x64.json"] = (200, self.signed_feed("windows-x64", changes={
            "build": 1009, "version": "0.1.9", "file": "windows-x64-1009-old.zip",
        }))
        run = subprocess.run
        published = []
        signed = {target: self.signed_feed(target) for target in self.archives}

        def dispatch(command, **kwargs):
            if command[0] != "pion-release":
                self.assertNotIn(release.SIGNING_SEED, kwargs.get("env", os.environ))
                self.assertNotIn(release.PION_SEED, kwargs.get("env", os.environ))
                return run(command, **kwargs)
            target = "-".join(command[3:5])
            self.assertEqual(kwargs["env"][release.PION_SEED], self.environment[release.SIGNING_SEED])
            self.assertNotIn(release.SIGNING_SEED, kwargs["env"])
            published.append((target, "--initial" in command))
            self.responses[f"/latest-{target}.json"] = (200, signed[target])
            return subprocess.CompletedProcess(command, 0)

        with patch.object(release, "ensure_release") as ensure, patch.object(release.subprocess, "run", dispatch):
            self.publish()
        ensure.assert_called_once()
        self.assertEqual(published, [("linux-x64", True), ("windows-x64", False)])
        self.assertEqual([entry[0] for entry in self.requests],
                         ["/latest-linux-x64.json", "/latest-windows-x64.json",
                          "/latest-linux-x64.json", "/latest-windows-x64.json"])

    def test_failed_public_readback_stops_before_the_next_platform(self):
        run = subprocess.run
        sleeps = []

        def dispatch(command, **kwargs):
            if command[0] == "pion-release":
                self.assertEqual(command[3:5], ["linux", "x64"])
                return subprocess.CompletedProcess(command, 0)
            return run(command, **kwargs)

        with patch.object(release, "ensure_release"), patch.object(release.subprocess, "run", dispatch):
            with self.assertRaisesRegex(SystemExit, r"still unavailable \(HTTP 404\)"):
                self.publish(retry_delays=(1.0, 2.0), sleep=sleeps.append)
        self.assertEqual(sleeps, [1.0, 2.0])
        self.assertEqual([entry[0] for entry in self.requests],
                         ["/latest-linux-x64.json", "/latest-windows-x64.json",
                          "/latest-linux-x64.json", "/latest-linux-x64.json", "/latest-linux-x64.json"])

    def test_transient_404_readback_retries_until_expected_manifest(self):
        run = subprocess.run
        sleeps = []
        signed = {target: self.signed_feed(target) for target in self.archives}
        linux_readbacks = [(404, b""), (404, b""), (200, signed["linux-x64"])]
        original_read = release.read_public_manifest

        def read_with_transient_404(url):
            if url.endswith("/latest-linux-x64.json") and linux_readbacks:
                status, body = linux_readbacks.pop(0)
                self.responses["/latest-linux-x64.json"] = (status, body)
            return original_read(url)

        def dispatch(command, **kwargs):
            if command[0] != "pion-release":
                return run(command, **kwargs)
            target = "-".join(command[3:5])
            if target != "linux-x64":
                self.responses[f"/latest-{target}.json"] = (200, signed[target])
            return subprocess.CompletedProcess(command, 0)

        # Preserve initial 404 probe for linux-x64 before switching to post-publish sequence.
        self.responses["/latest-linux-x64.json"] = (404, b"")
        with patch.object(release, "ensure_release"), patch.object(release.subprocess, "run", dispatch):
            linux_probe_seen = False

            def read_after_probe(url):
                nonlocal linux_probe_seen
                if url.endswith("/latest-linux-x64.json"):
                    if not linux_probe_seen:
                        linux_probe_seen = True
                        return original_read(url)
                    return read_with_transient_404(url)
                return original_read(url)

            with patch.object(release, "read_public_manifest", read_after_probe):
                self.publish(retry_delays=(1.0, 2.0, 4.0), sleep=sleeps.append)
        self.assertEqual(sleeps, [1.0, 2.0])
        self.assertEqual(linux_readbacks, [])

    def test_transient_stale_build_readback_retries_until_expected_manifest(self):
        stale = self.signed_feed("linux-x64", changes={
            "build": 1009, "version": "0.1.9", "file": "linux-x64-1009-old.tar.gz",
        })
        expected_feed = self.signed_feed("linux-x64")
        windows_feed = self.signed_feed("windows-x64")
        self.responses["/latest-linux-x64.json"] = (200, stale)
        self.responses["/latest-windows-x64.json"] = (200, windows_feed)
        post_publish = [stale, expected_feed]
        sleeps = []
        run = subprocess.run
        original_read = release.read_public_manifest
        linux_probe_seen = False

        def read_after_probe(url):
            nonlocal linux_probe_seen
            if url.endswith("/latest-linux-x64.json"):
                if not linux_probe_seen:
                    linux_probe_seen = True
                    return original_read(url)
                self.responses["/latest-linux-x64.json"] = (200, post_publish.pop(0))
            return original_read(url)

        def dispatch(command, **kwargs):
            if command[0] == "pion-release":
                self.assertEqual(command[3:5], ["linux", "x64"])
                return subprocess.CompletedProcess(command, 0)
            return run(command, **kwargs)

        with patch.object(release, "ensure_release"), \
             patch.object(release.subprocess, "run", dispatch), \
             patch.object(release, "read_public_manifest", read_after_probe):
            self.publish(retry_delays=(1.0, 2.0), sleep=sleeps.append)
        self.assertEqual(sleeps, [1.0])
        self.assertEqual(post_publish, [])

    def test_persistent_stale_build_readback_exhausts_retries(self):
        stale = self.signed_feed("linux-x64", changes={
            "build": 1009, "version": "0.1.9", "file": "linux-x64-1009-old.tar.gz",
        })
        self.responses["/latest-linux-x64.json"] = (200, stale)
        sleeps = []
        run = subprocess.run

        def dispatch(command, **kwargs):
            if command[0] == "pion-release":
                return subprocess.CompletedProcess(command, 0)
            return run(command, **kwargs)

        with patch.object(release, "ensure_release"), patch.object(release.subprocess, "run", dispatch):
            with self.assertRaisesRegex(SystemExit, r"still serving stale build 1009, expected 1010"):
                self.publish(retry_delays=(1.0, 2.0), sleep=sleeps.append)
        self.assertEqual(sleeps, [1.0, 2.0])

    def test_readback_conflict_and_verification_failure_do_not_retry(self):
        cases = [
            (
                "same-build-sha256-mismatch",
                self.signed_feed("linux-x64", changes={"sha256": "0" * 64}),
                r"does not match published build 1010",
            ),
            (
                "newer-build-conflict",
                self.signed_feed("linux-x64", changes={
                    "build": 1011, "version": "0.1.11", "file": "linux-x64-1011-new.tar.gz",
                }),
                r"newer build 1011, expected 1010",
            ),
            (
                "tampered-signature",
                self.signed_feed("linux-x64", tampered=True),
                r"failed verification",
            ),
        ]
        run = subprocess.run

        def dispatch(command, **kwargs):
            if command[0] == "pion-release":
                return subprocess.CompletedProcess(command, 0)
            return run(command, **kwargs)

        for name, bad_feed, pattern in cases:
            with self.subTest(case=name):
                self.requests.clear()
                self.responses = {"/latest-windows-x64.json": (200, self.signed_feed("windows-x64"))}
                sleeps = []
                original_read = release.read_public_manifest
                linux_probe_seen = False

                def read_after_probe(url):
                    nonlocal linux_probe_seen
                    if url.endswith("/latest-linux-x64.json"):
                        if not linux_probe_seen:
                            linux_probe_seen = True
                            return original_read(url)
                        self.responses["/latest-linux-x64.json"] = (200, bad_feed)
                    return original_read(url)

                with patch.object(release, "ensure_release"), \
                     patch.object(release.subprocess, "run", dispatch), \
                     patch.object(release, "read_public_manifest", read_after_probe):
                    with self.assertRaisesRegex(SystemExit, pattern):
                        self.publish(retry_delays=(1.0, 2.0), sleep=sleeps.append)
                self.assertEqual(sleeps, [])
                self.assertEqual([entry[0] for entry in self.requests],
                                 ["/latest-linux-x64.json", "/latest-windows-x64.json", "/latest-linux-x64.json"])

    def test_build_encoding_and_legacy_publish_gate(self):
        self.assertEqual(release.release_build("1.2.3"), 1002003)
        for version in ("0.0.0", "0.1000.0", "0.0.1000", "2148.0.0", "0.01.0"):
            with self.subTest(version=version), self.assertRaises(SystemExit):
                release.release_build(version)
        workflow = (Path(__file__).resolve().parents[2] / ".github/workflows/release.yml").read_text()
        legacy = workflow.split("\n  publish:\n", 1)[1].split("\n  installer-dry-run:\n", 1)[0]
        self.assertIn("    needs: [sign-release, publish-unified]\n", legacy)
