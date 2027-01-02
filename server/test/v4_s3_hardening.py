#!/usr/bin/env python3
"""Run the sync service against an isolated MinIO bucket."""

import argparse
import base64
from contextlib import ExitStack, contextmanager
from hashlib import sha256
import hmac
import http.client
import json
import os
from pathlib import Path
import secrets
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
from urllib.parse import quote, urlencode, urlsplit
import xml.etree.ElementTree as ET


class Minio:
    """Path-style SigV4 for the isolated, loopback MinIO fixture."""

    def __init__(self, host, access, secret, secure=False):
        self.host = host
        self.access = access
        self.secret = secret
        self.connection = http.client.HTTPSConnection if secure else http.client.HTTPConnection

    def request(self, method, bucket, key="", data=b"", **params):
        path = "/" + bucket + ("/" + quote(key, safe="/") if key else "")
        query = urlencode(sorted(params.items()), quote_via=quote, safe="")
        stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
        scope = [stamp[:8], "us-east-1", "s3", "aws4_request"]
        digest = sha256(data).hexdigest()
        headers = {"host": self.host, "x-amz-content-sha256": digest, "x-amz-date": stamp}
        signed = ";".join(sorted(headers))
        canonical = "".join(f"{k}:{headers[k]}\n" for k in sorted(headers))
        request = "\n".join([method, path, query, canonical, signed, digest])
        sign = "\n".join(["AWS4-HMAC-SHA256", stamp, "/".join(scope), sha256(request.encode()).hexdigest()])
        signing_key = ("AWS4" + self.secret).encode()
        for component in scope:
            signing_key = hmac.digest(signing_key, component.encode(), "sha256")
        signature = hmac.digest(signing_key, sign.encode(), "sha256").hex()
        headers["Authorization"] = (
            f"AWS4-HMAC-SHA256 Credential={self.access}/{'/'.join(scope)}, "
            f"SignedHeaders={signed}, Signature={signature}"
        )
        conn = self.connection(self.host, timeout=25)
        try:
            conn.request(method, path + ("?" + query if query else ""), data, headers)
            response = conn.getresponse()
            body = response.read()
            if response.status == 404 and method == "HEAD":
                # S3 does not send an XML NoSuchKey body for HEAD.
                raise FileNotFoundError(path)
            if not 200 <= response.status < 300:
                raise AssertionError((method, path, response.status, body))
            return response.headers, body
        finally:
            conn.close()

    def make_bucket(self, bucket):
        self.request("PUT", bucket)

    def get_object(self, bucket, key):
        return self.request("GET", bucket, key)[1]

    def stat_object(self, bucket, key):
        return int(self.request("HEAD", bucket, key)[0]["Content-Length"])

    def put_object(self, bucket, key, data):
        self.request("PUT", bucket, key, data)

    def remove_object(self, bucket, key):
        self.request("DELETE", bucket, key)

    def list_objects(self, bucket, prefix):
        params = {"list-type": "2", "prefix": prefix}
        while True:
            page = ET.fromstring(self.request("GET", bucket, **params)[1])
            for entry in page.findall("{*}Contents"):
                yield entry.findtext("{*}Key")
            if page.findtext("{*}IsTruncated") == "false":
                return
            token = page.findtext("{*}NextContinuationToken")
            assert token and token != params.get("continuation-token")
            params["continuation-token"] = token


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
        except (OSError, URLError):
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


def b64(data):
    return base64.urlsafe_b64encode(data).decode().rstrip("=")


def connect(stack, port, root, bearer):
    sock = stack.enter_context(socket.create_connection(("127.0.0.1", port), 10))
    stream = stack.enter_context(sock.makefile("rb"))
    key = base64.b64encode(secrets.token_bytes(16)).decode()
    sock.sendall((f"GET {root}/events HTTP/1.1\r\nHost: localhost:{port}\r\n"
                  f"Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: {key}\r\n"
                  "Sec-WebSocket-Version: 13\r\n\r\n").encode())
    assert b" 101 " in stream.readline()
    while True:
        line = stream.readline()
        assert line
        if line == b"\r\n":
            break
    mask = secrets.token_bytes(4)
    sock.sendall(bytes([129, 128 + len(bearer)]) + mask +
                 bytes(x ^ mask[i % 4] for i, x in enumerate(bearer.encode())))

    def receive():
        op, size = stream.read(2)
        assert op == 129 and size <= 126
        if size == 126:
            size = int.from_bytes(stream.read(2), "big")
        payload = stream.read(size)
        assert payload.startswith(b"{"), payload
        return json.loads(payload)
    return receive


def scenario(args, s3, bucket, stack, tmp):
    fixture = json.loads(subprocess.check_output(["gleam", "run", "-m", "v4_test"],
                                                 cwd=args.server_dir).splitlines()[-1])
    paths = sorted(args.server_dir.resolve().glob("build/dev/erlang/*/ebin"))
    command = ["erl", "-noshell", "-pa", *map(str, paths), "-eval", "droppass@@main:run(droppass)"]

    def start():
        port = free_port()
        env = dict(os.environ, DROPPASS_STORAGE="s3://" + bucket, DROPPASS_PORT=str(port),
                   DROPPASS_BIND="127.0.0.1", DROPPASS_S3_ENDPOINT=args.s3_endpoint,
                   DROPPASS_S3_REGION="us-east-1", DROPPASS_S3_PATH_STYLE="true",
                   DROPPASS_S3_ACCESS_KEY_ID=args.s3_access_key,
                   DROPPASS_S3_SECRET_ACCESS_KEY=args.s3_secret_key,
                   DROPPASS_REDIS_URL=args.redis_url)
        log = tmp / str(port)
        proc = stack.enter_context(running(command, env, log))
        wait_for_endpoint(port, "/healthz", proc, log)
        return port

    writer, peer = start(), start()
    now = int(time.time())

    def session(sub):
        raw = secrets.token_bytes(32)
        digest = sha256(raw).hexdigest()
        session_data = dict(sub=sub, device_id="dev_a", afk_sid=None, token_hash=digest,
                            created_at=now, expires_at=now+600, revoked=False)
        s3.put_object(bucket, "v4/sessions/" + digest, json.dumps(session_data).encode())
        org = "v4/org_members/" + sha256(b"org_1").hexdigest() + "/"
        s3.put_object(bucket, org + sha256(sub.encode()).hexdigest(),
                      b'{"status":"active","last_event_seq":1,"pending_vaults":[]}')
        return b64(raw)

    alice, bob = session("alice"), session("bob")
    vid = fixture["id"]
    root = "/v4/vaults/" + vid

    def call(path, method="GET", body=None, status=200, token=alice, port=writer):
        code, data = request(port, path, method, body, token)
        assert code == status, (method, path, code, data)
        return data

    assert call("/v4/vaults") == {"vaults": [], "org_ids": []}
    head = call(root, "PUT", fixture["create"], 201)
    assert call("/v4/vaults", port=peer) == {"vaults": [dict(vault_id=vid, role="owner", org_id="org_1")], "org_ids": []}
    leases = root + "/leases"
    call(leases, token=bob, status=403)
    receive = connect(stack, peer, root, alice)
    assert receive() == dict(event="vault.connected", vault_id=vid, seq=0, manifest_rev=1, epoch=1)
    record = dict(vault_id=vid, epoch=1, item_id="i1", field_key="password", ver=1,
                  base_ver=0, nonce=b64(bytes([5])*12), ciphertext=b64(b"ct"))
    call(root+"/commits", "POST", dict(seq=1, epoch=1, manifest_rev=1, author_sub="alice",
         manifest_hash=head["manifest_hash"], records=[record], author_signature=fixture["signature"]))
    assert receive() == dict(event="vault.committed", vault_id=vid, seq=1, manifest_rev=1, epoch=1)
    call(root+"/manifest", "PUT", fixture["update"])
    assert receive() == dict(event="manifest.updated", vault_id=vid, manifest_rev=2, epoch=1, succession=False)
    assert call("/v4/vaults", token=bob) == {"vaults": [dict(vault_id=vid, role="admin", org_id="org_1")], "org_ids": []}
    raw = secrets.token_bytes(32)
    claim = dict(claim_token=b64(raw))
    body = dict(verifier=b64(sha256(raw).digest()), share=b64(secrets.token_bytes(32)), expires=None)
    path = leases + "/" + secrets.token_hex(16)
    summary = call(path, "PUT", body, 201)
    assert set(summary) == {"lease_id", "expires", "label", "created_by", "created_at"}
    assert call(leases, port=peer) == {"leases": [summary]}
    call(path, "PUT", body, 409)
    assert call(path+"/claim", "POST", claim, token=None, port=peer) == dict(share=body["share"], expires=None)
    expires = int(time.time()) + 2
    assert call(path, "PATCH", dict(expires=expires)) == dict(summary, expires=expires)
    time.sleep(2.1)
    wrong = dict(claim_token=b64(secrets.token_bytes(32)))
    assert call(path+"/claim", "POST", wrong, 410, None, peer) == {"error": "lease_unavailable"}
    call(path, "PATCH", {}, 400)
    assert s3.stat_object(bucket, path[1:]+".json") > 0
    assert call(path+"/claim", "POST", claim, 410, None, peer) == {"error": "lease_expired"}
    assert not list(s3.list_objects(bucket, leases[1:]+"/"))
    call(path, "PUT", body, 201)
    call(path, "DELETE", status=204)
    assert call(path+"/claim", "POST", claim, 410, None, peer) == {"error": "lease_unavailable"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--server-dir", type=Path, default=Path("."))
    for option in ("s3-endpoint", "s3-access-key", "s3-secret-key", "redis-url"):
        parser.add_argument("--" + option, required=True)
    args = parser.parse_args()
    endpoint = urlsplit(args.s3_endpoint)
    s3 = Minio(endpoint.netloc, args.s3_access_key, args.s3_secret_key, endpoint.scheme == "https")
    bucket = "v4-" + secrets.token_hex(12)
    s3.make_bucket(bucket)
    try:
        with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
            scenario(args, s3, bucket, stack, Path(tmp))
    finally:
        for key in list(s3.list_objects(bucket, "")):
            s3.remove_object(bucket, key)
        s3.request("DELETE", bucket)
    print("Profile 4 MinIO and cross-instance Redis events OK")
