#!/usr/bin/env python3
"""Run the native sync service against an isolated MinIO process."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
from hashlib import sha256
import http.client
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
import json
import os
from pathlib import Path
import secrets
import socket
import subprocess
import tempfile
from threading import Event, Thread
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
from urllib.parse import urlsplit

from minio import Minio
from minio.error import S3Error


def free_port():
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        return listener.getsockname()[1]


def request(port, path, method="GET", body=None, token=None):
    headers = {"Accept": "application/json"}
    if token is not None:
        headers["Authorization"] = "Bearer " + token
    data = None
    if body is not None:
        if isinstance(body, bytes):
            data = body
            headers["Content-Type"] = "application/octet-stream"
        else:
            data = json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
    req = Request(f"http://127.0.0.1:{port}{path}", data, headers, method=method)
    try:
        reply = urlopen(req, timeout=25)
    except HTTPError as http_error:
        reply = http_error
    with reply:
        raw = reply.read()
        content_type = reply.headers.get_content_type()
        if content_type == "application/octet-stream":
            return reply.status, raw
        if raw and content_type != "application/json":
            return reply.status, raw[:256].decode(errors="replace")
        return reply.status, json.loads(raw) if raw else None


def wait_for_endpoint(port, path, process, log):
    deadline = time.monotonic() + 25
    while time.monotonic() < deadline and process.poll() is None:
        try:
            with urlopen(f"http://127.0.0.1:{port}{path}", timeout=1) as response:
                if response.status == 200:
                    return
        except (TimeoutError, URLError):
            time.sleep(0.05)
    raise AssertionError(f"service did not start on port {port}: {log.read_text()[-2000:]}")


@contextmanager
def running(args, env, log):
    with log.open("wb") as output:
        child = subprocess.Popen(args, env=env, stdout=output, stderr=output)
        try:
            yield child
        finally:
            if child.poll() is None:
                child.terminate()
                try:
                    child.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    child.kill()
                    child.wait()


class Gate:
    """Hold a signed head CAS after its immutable object has reached MinIO."""

    def __init__(self, target_port):
        self.target_port = target_port
        self.pause_on = None
        self.paused = Event()
        self.release = Event()
        self.discard = False
        self.status = None

    def hold(self, path):
        self.paused.clear()
        self.release.clear()
        self.pause_on = path
        self.discard = False
        self.status = None

    def forward(self, request, body, headers):
        held = (
            request.command == "PUT"
            and request.path == self.pause_on
            and request.headers.get("If-Match") is not None
        )
        if held:
            self.pause_on = None
            self.paused.set()
            if not self.release.wait(timeout=20) or self.discard:
                return 503, [], b""
        connection = http.client.HTTPConnection("127.0.0.1", self.target_port, timeout=20)
        try:
            connection.request(request.command, request.path, body, headers)
            response = connection.getresponse()
            data = response.read()
            if held:
                self.status = response.status
            return response.status, response.getheaders(), data
        finally:
            connection.close()


@contextmanager
def proxy(target_port):
    gate = Gate(target_port)

    class Handler(BaseHTTPRequestHandler):
        def forward(self):
            body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
            status, headers, data = gate.forward(self, body, dict(self.headers))
            self.send_response(status)
            for name, value in headers:
                if name.lower() not in {"content-length", "transfer-encoding", "connection"}:
                    self.send_header(name, value)
            self.send_header("content-length", str(len(data)))
            self.end_headers()
            try:
                self.wfile.write(data)
            except BrokenPipeError:
                pass

        do_GET = do_PUT = do_HEAD = forward

        def log_message(self, *_):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield server.server_port, gate
    finally:
        gate.release.set()
        server.shutdown()
        thread.join()
        server.server_close()


def bootstrap_for(endpoint):
    vault = endpoint.rsplit("/", 1)[-1].encode("ascii")
    wire = (bytes.fromhex("86037820") + vault + b"\x50" + secrets.token_bytes(16)
            + bytes.fromhex("841a0001000003041820824c") + secrets.token_bytes(12)
            + bytes.fromhex("5830") + secrets.token_bytes(48)
            + bytes.fromhex("5920fd83590a20") + bytes(2592)
            + bytes.fromhex("5904c0") + bytes(1216)
            + bytes.fromhex("591213") + bytes(4627))
    return {"bootstrap": base64.b64encode(wire).decode()}


def operation(after, mutations):
    return {"after": after, "operation": secrets.token_hex(16), "mutations": mutations}


def put(item, time, value):
    return {
        "record": {"item": item, "field": None},
        "timestamp": time,
        "ciphertext": base64.b64encode(value.encode()).decode(),
    }


def link(item, field, time, digest):
    return {"record": {"item": item, "field": field}, "timestamp": time, "blob": digest}


def wait_snapshot(call, through):
    deadline = time.monotonic() + 20
    while True:
        status, data = call("/pull?after=0")
        assert status == 200, (status, data)
        if data["snapshot"] is not None and data["snapshot"]["through"] == through:
            return data
        assert time.monotonic() < deadline, f"no snapshot through {through}"
        time.sleep(0.05)


def scenario(binary, minio_binary, directory, native_vault_repo=None, redis_url=None, large_blob=False, single_instance=False):
    access = secrets.token_hex(12)
    secret = secrets.token_hex(24)
    token = base64.b64encode(secrets.token_bytes(32)).decode()
    vault = secrets.token_hex(16)
    endpoint = f"/v1/vaults/{vault}"
    bucket = "droppass-test"
    key = f"/{bucket}/vaults/{vault}/head"

    with ExitStack() as stack:
        s3_port = free_port()
        s3_log = directory / "minio.log"
        s3 = stack.enter_context(
            running(
                [str(minio_binary), "server", "--address", f"127.0.0.1:{s3_port}",
                 "--console-address", "127.0.0.1:0", str(directory / "objects")],
                {**os.environ, "MINIO_ROOT_USER": access, "MINIO_ROOT_PASSWORD": secret,
                 "MINIO_BROWSER": "off", "MINIO_UPDATE": "off"},
                s3_log,
            )
        )
        wait_for_endpoint(s3_port, "/minio/health/ready", s3, s3_log)
        minio = Minio(f"127.0.0.1:{s3_port}", access, secret, secure=False)
        minio.make_bucket(bucket)

        proxy_port, gate = stack.enter_context(proxy(s3_port))
        pool = stack.enter_context(ThreadPoolExecutor(max_workers=2))

        def service(name, backend_port):
            port = free_port()
            env = {
                **os.environ,
                "DROPPASS_STORAGE": f"s3://{bucket}",
                "DROPPASS_PORT": str(port),
                "DROPPASS_BIND": "127.0.0.1",
                "DROPPASS_S3_ENDPOINT": f"http://127.0.0.1:{backend_port}",
                "DROPPASS_S3_REGION": "us-east-1",
                "DROPPASS_S3_ACCESS_KEY_ID": access,
                "DROPPASS_S3_SECRET_ACCESS_KEY": secret,
            }
            env.pop("DROPPASS_REDIS_URL", None)
            if redis_url is not None:
                env["DROPPASS_REDIS_URL"] = redis_url
            env.pop("AWS_SESSION_TOKEN", None)
            log = directory / f"{name}.log"
            child = stack.enter_context(running([str(binary)], env, log))
            wait_for_endpoint(port, "/healthz", child, log)
            return port, child

        if single_instance:
            desktop, _ = service("desktop", s3_port)
            assert request(desktop, endpoint, "PUT", bootstrap_for(endpoint), token)[0] == 201
            # Base64 and JSON framing put the request above Wisp's old cap.
            mutation = put(secrets.token_hex(16), 1, "x" * 6_000_000)
            status, appended = request(
                desktop, endpoint + "/append", "POST", operation(0, [mutation]), token
            )
            assert (status, appended) == (200, {"sequence": 1, "head": 1})
            native_vault_checks(native_vault_repo, directory, desktop, desktop)
            return

        writer, writer_proc = service("writer", proxy_port)
        peer, _ = service("peer", s3_port)

        def call(port, route="", method="GET", data=None):
            return request(port, endpoint + route, method, data, token)

        bootstrap = bootstrap_for(endpoint)
        invalid = bootstrap_for("/" + secrets.token_hex(16))
        assert call(peer, method="PUT", data=invalid) == (400, {"error": "invalid_bootstrap"})
        assert call(peer, method="PUT", data=bootstrap) == (201, {"sequence": 0})
        assert request(peer, endpoint + "/bootstrap") == (200, bootstrap)
        assert request(peer, endpoint + "/pull?after=0")[0] == 401

        if redis_url is not None:
            approval_relay_invariants(peer, endpoint, token, redis_url)

        item = secrets.token_hex(16)
        crash = operation(0, [put(item, 10, "encrypted metadata A")])
        gate.hold(key)
        crashed = pool.submit(call, writer, "/append", "POST", crash)
        assert gate.paused.wait(20), "writer never reached its head CAS"
        assert minio.stat_object(bucket, f"vaults/{vault}/log/1").size > 0
        assert call(peer, "/pull?after=0") == (200, {
            "head": 0, "through": 0, "snapshot": None, "changes": [],
        })
        writer_proc.kill()
        writer_proc.wait(timeout=5)
        gate.discard = True
        gate.release.set()
        try:
            crashed.result(timeout=5)
        except (ConnectionError, URLError):
            pass
        else:
            raise AssertionError("killed writer returned an HTTP response")
        second = operation(0, [put(item, 20, "encrypted metadata B")])
        resumed = call(peer, "/append", "POST", second)
        assert resumed == (200, {"sequence": 2, "head": 2}), resumed
        assert call(peer, "/append", "POST", crash) == (200, {"sequence": 1, "head": 2})
        print("S3 crash after immutable PUT: uncommitted record hidden and next writer published it", flush=True)

        writer, _ = service("new-writer", proxy_port)
        slow = operation(2, [put(item, 30, "encrypted metadata C")])
        competing = operation(2, [put(item, 40, "encrypted metadata D")])
        gate.hold(key)
        delayed = pool.submit(call, writer, "/append", "POST", slow)
        assert gate.paused.wait(20), "writer did not reach the conflicting CAS"
        assert call(peer, "/append", "POST", competing) == (200, {"sequence": 4, "head": 4})
        gate.release.set()
        assert delayed.result(timeout=20) == (200, {"sequence": 3, "head": 4})
        assert gate.status == 412, gate.status
        print("S3 head CAS conflict: loser reloaded and found its committed operation", flush=True)

        gate.hold(key)
        compacting = pool.submit(call, writer, "/compact", "POST", {"snapshot": secrets.token_hex(16)})
        assert gate.paused.wait(20), "compactor did not reach the snapshot CAS"
        payload = b"encrypted blob fixture"
        field = secrets.token_hex(16)
        digest = sha256(payload).hexdigest()
        blob_route = f"/blob/{item}/{digest}"
        pending_blob = operation(4, [link(item, field, 50, digest)])
        assert call(peer, "/append", "POST", pending_blob) == (409, {"error": "missing_blob"})
        bad_upload = call(peer, blob_route, "PUT", b"different encrypted bytes")
        assert bad_upload == (400, {"error": "digest_mismatch"}), bad_upload
        assert call(peer, blob_route, "HEAD")[0] == 404
        uploaded = call(peer, blob_route, "PUT", payload)
        assert uploaded[0] == 204, uploaded
        assert call(peer, blob_route) == (200, payload)
        blob = pending_blob
        assert call(peer, "/append", "POST", blob) == (200, {"sequence": 5, "head": 5})
        gate.release.set()
        assert compacting.result(timeout=20) == (409, {"error": "head_conflict"})
        assert gate.status == 412, gate.status
        compact_status, _ = call(peer, "/compact", "POST", {"snapshot": secrets.token_hex(16)})
        assert compact_status in (200, 409), compact_status
        data = wait_snapshot(lambda route: call(peer, route), 5)
        assert data["head"] == data["through"] == 5 and data["changes"] == []
        live = {(entry["mutation"]["record"]["field"], entry["sequence"])
                for entry in data["snapshot"]["records"]}
        assert live == {(None, 4), (field, 5)}, live
        print("S3 append versus compaction: stale snapshot rejected, next snapshot contains both winners", flush=True)

        delete = operation(5, [{"delete": item}])
        deleted = call(peer, "/append", "POST", delete)
        assert deleted == (200, {"sequence": 6, "head": 6}), deleted
        for mutation in (put(item, 40, "offline ciphertext"), link(item, field, 40, digest)):
            stale = operation(4, [mutation])
            assert call(writer, "/append", "POST", stale) == (409, {"error": "tombstoned"})
        assert call(peer, blob_route, "PUT", payload) == (409, {"error": "tombstoned"})
        assert call(peer, blob_route) == (410, {"error": "tombstoned"})
        erased_key = f"vaults/{vault}/blob/{item}/{digest}"
        wait_deleted_object(minio, bucket, erased_key)

        # Model an upload that reached storage after the first cleanup and
        # then crashed before rechecking the committed tombstone.
        minio.put_object(bucket, erased_key, BytesIO(payload), len(payload))
        retried, _ = call(peer, "/compact", "POST", {"snapshot": secrets.token_hex(16)})
        assert retried in (200, 409), retried
        wait_deleted_object(minio, bucket, erased_key)
        status, after_delete = call(peer, "/pull?after=5")
        assert status == 200 and after_delete["through"] == 6
        if after_delete["snapshot"] is None:
            assert after_delete["changes"][0]["mutations"] == delete["mutations"]
        else:
            assert after_delete["snapshot"]["tombstones"][item] == 6
        print("S3 tombstone rejected offline writes and removed the encrypted object", flush=True)

        automatic = f"/v1/vaults/{secrets.token_hex(16)}"
        assert request(peer, automatic, "PUT", bootstrap_for(automatic), token)[0] == 201
        for after, text in enumerate(("seed", "metadata update for byte-triggered checkpoint")):
            update = operation(after, [put(item, after, text)])
            assert request(peer, automatic + "/append", "POST", update, token)[0] == 200
        data = wait_snapshot(lambda route: request(peer, automatic + route, token=token), 2)
        assert data["snapshot"]["records"][0]["sequence"] == 2
        print("S3 compacted two updates using the actual replay bytes", flush=True)

        attachment = {}
        if large_blob:
            path, digest = streaming_blob_round_trip(peer, automatic, token, item, directory)
            attachment = {
                "DROPPASS_SYNC_E2E_ATTACHMENT": str(path),
                "DROPPASS_SYNC_E2E_ATTACHMENT_SHA256": digest,
            }

        if native_vault_repo is not None:
            desktop, _ = service("desktop", s3_port)
            native_vault_checks(native_vault_repo, directory, desktop,
                                peer if redis_url else desktop, attachment)


def native_vault_checks(repo, directory, desktop, peer, attachment=None):
    pion = os.environ.get("PIONC", "pionc")
    cli = directory / "remote-test-cli"
    env = {
        **os.environ, **(attachment or {}),
        "DROPPASS_SYNC_E2E_SERVER": f"http://127.0.0.1:{desktop}",
        "DROPPASS_SYNC_E2E_PEER": f"http://127.0.0.1:{peer}",
        "DROPPASS_SYNC_E2E_DIR": str(directory / "desktop-devices"),
        "DROPPASS_REMOTE_E2E_DIR": str(directory / "remote-devices"),
        "DROPPASS_E2E_CLI": str(cli),
    }
    subprocess.run([pion, "build", "apps/cli", "-o", str(cli)], cwd=repo, env=env, check=True)
    for test in (
        "two native vault devices round-trip encrypted records via sync events",
        "remote CLI approval returns a vault-authenticated secret and reuses the local grant",
        "non-default Argon2 bootstrap registers and unlocks from the sync service",
    ):
        subprocess.run([pion, "test", "apps/vault", "--filter", test], cwd=repo, env=env, check=True)


def approval_relay_invariants(port, endpoint, token, redis_url):
    redis = urlsplit(redis_url)
    # The harness only mutates its isolated Redis fixture on loopback.
    assert redis.scheme == "redis" and redis.hostname == "127.0.0.1" and redis.port

    def redis_lines(parts, count):
        payload = b"*%d\r\n" % len(parts)
        payload += b"".join(b"$%d\r\n" % len(part) + part + b"\r\n" for part in parts)
        with socket.create_connection((redis.hostname, redis.port), timeout=2) as stream:
            stream.sendall(payload)
            with stream.makefile("rb") as lines:
                return [lines.readline() for _ in range(count)]

    def new_request(expiry):
        path = endpoint + "/approvals/" + secrets.token_hex(16)
        receipt = base64.b64encode(secrets.token_bytes(32)).decode()
        return path, {"expires": expiry, "receipt": receipt, "packet": "opaque-request"}

    def redis_key(path):
        return (b"droppass:approval:" + endpoint.rsplit("/", 1)[-1].encode()
                + b":" + path.rsplit("/", 1)[-1].encode())

    def wait_subscriber(path):
        channel = b"droppass:wait:" + base64.urlsafe_b64encode(sha256(redis_key(path)).digest())[:32]
        deadline = time.monotonic() + 5
        while redis_lines([b"PUBSUB", b"NUMSUB", channel], 4)[-1] != b":1\r\n":
            assert time.monotonic() < deadline, "collector did not subscribe"
            time.sleep(0.01)

    def respond(path):
        return request(port, path + "/response", "PUT", {"packet": "opaque-result"}, token)

    def receive(path, body):
        return request(port, path + "/receive", "POST", {"receipt": body["receipt"]})

    expired, expired_body = new_request(int(time.time()) - 1)
    assert request(port, expired + "/request", "PUT", expired_body)[0] == 400
    expiring, expiring_body = new_request(int(time.time()) + 2)
    assert request(port, expiring + "/request", "PUT", expiring_body)[0] == 201
    assert receive(expiring, expiring_body)[0] == 410

    with ThreadPoolExecutor() as waiting:
        path, body = new_request(int(time.time()) + 120)
        assert request(port, path + "/request", "PUT", body)[0] == 201
        assert request(port, path + "/request", "PUT", body)[0] == 409
        assert request(port, path + "/request")[0] == 401
        first = waiting.submit(receive, path, body)
        wait_subscriber(path)
        assert not first.done(), "collector returned before approval"
        assert respond(path)[0] == 200
        assert first.result(timeout=5) == (200, {"packet": "opaque-result"})
        assert receive(path, body)[0] == 410
        assert respond(path)[0] == 410

        lost, lost_body = new_request(int(time.time()) + 120)
        assert request(port, lost + "/request", "PUT", lost_body)[0] == 201
        interrupted = waiting.submit(receive, lost, lost_body)
        wait_subscriber(lost)
        assert redis_lines([b"DEL", redis_key(lost)], 1) == [b":1\r\n"]
        assert int(redis_lines([b"CLIENT", b"KILL", b"TYPE", b"PUBSUB"], 1)[0][1:]) > 0
        assert interrupted.result(timeout=5) == (503, {"error": "relay_disconnected"})
        assert respond(lost)[0] == 410
        assert receive(lost, lost_body)[0] == 410
    assert request(port, endpoint + "/bootstrap")[0] == 200
    print("Redis approval long poll woke for an answer, expired, and recovered safely after lost state", flush=True)


def wait_deleted_object(minio, bucket, key):
    deadline = time.monotonic() + 20
    while True:
        try:
            minio.stat_object(bucket, key)
        except S3Error as failure:
            assert failure.code in ("NoSuchKey", "NotFound"), failure.code
            return
        assert time.monotonic() < deadline, "tombstone left the encrypted object in MinIO"
        time.sleep(0.05)


def streaming_blob_round_trip(port, vault, token, item, directory):
    # Exceed the old buffered S3 adapter's response limit without holding
    # the complete fixture in memory on either the server or this client.
    sample = directory / "large-ciphertext"
    digest = sha256()
    block = secrets.token_bytes(1024 * 1024)
    with sample.open("wb") as output:
        for _ in range(65):
            digest.update(block)
            output.write(block)
    url = f"http://127.0.0.1:{port}{vault}/blob/{item}/{digest.hexdigest()}"
    headers = {"Authorization": "Bearer " + token, "Content-Length": str(sample.stat().st_size)}
    with sample.open("rb") as payload:
        with urlopen(Request(url, payload, headers, method="PUT"), timeout=25) as uploaded:
            assert uploaded.status == 204
    received = sha256()
    with urlopen(Request(url, headers={"Authorization": "Bearer " + token}), timeout=25) as download:
        assert download.status == 200
        while block := download.read(64 * 1024):
            received.update(block)
    assert received.digest() == digest.digest()
    print("Native S3 streaming preserved a ciphertext object larger than the former memory cap", flush=True)
    return sample, digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("server", type=Path)
    parser.add_argument("minio", type=Path)
    parser.add_argument("--native-vault-repo", type=Path)
    parser.add_argument("--redis-url")
    parser.add_argument("--large-blob", action="store_true")
    parser.add_argument("--single-instance", action="store_true")
    args = parser.parse_args()
    if args.single_instance and (not args.native_vault_repo or args.redis_url or args.large_blob):
        parser.error("--single-instance needs --native-vault-repo and runs without Redis or the large blob fixture")
    with tempfile.TemporaryDirectory(prefix="droppass-s3-") as directory:
        fixture = Path(directory)
        try:
            scenario(args.server.resolve(), args.minio.resolve(), fixture,
                     args.native_vault_repo, args.redis_url, args.large_blob, args.single_instance)
        except Exception:
            for name in ("writer", "new-writer", "peer", "desktop"):
                log = fixture / f"{name}.log"
                if log.exists():
                    print(f"{name} service log:\n{log.read_text(errors='replace')[-3000:]}", flush=True)
            raise


if __name__ == "__main__":
    main()
