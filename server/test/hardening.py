"""Loopback Mist regression suite. Run from server after gleam build using only the Python standard library."""
import argparse
import base64
from contextlib import contextmanager
import hashlib
import http.client
import json
import os
import secrets
import select
import socket
import struct
import subprocess
import tempfile
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlsplit


objects = {}
calls = []
lock = threading.Lock()


def tag(data):
    return '"' + hashlib.sha256(data).hexdigest() + '"'


class S3(BaseHTTPRequestHandler):
    fault = None

    def log_message(self, *_):
        pass

    def handle_request(self):
        url = urlsplit(self.path)
        key = unquote(url.path).split("/", 2)[-1]
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        with lock:
            calls.append((self.command, self.path))
            if self.fault == self.command or (self.fault == "LIST" and url.query):
                return
            value = objects.get(key)
            if url.query:
                prefix = parse_qs(url.query)["prefix"][0]
                calls.append(("LIST", prefix))
                xml = "<ListBucketResult><IsTruncated>false</IsTruncated>"
                dirs = set()
                for name, data in objects.items():
                    if not name.startswith(prefix):
                        continue
                    suffix = name[len(prefix):]
                    if "/" in suffix:
                        dirs.add(prefix + suffix.split("/")[0] + "/")
                    else:
                        xml += f"<Contents><Key>{name}</Key><Size>{len(data)}</Size></Contents>"
                for directory in dirs:
                    xml += f"<CommonPrefixes><Prefix>{directory}</Prefix></CommonPrefixes>"
                return self.reply(200, (xml + "</ListBucketResult>").encode())
            if self.command == "DELETE":
                objects.pop(key, None)
                return self.reply(204)
            if self.command == "PUT":
                if "If-None-Match" in self.headers and value is not None:
                    return self.reply(412)
                if "If-Match" in self.headers and (
                    value is None or self.headers["If-Match"] != tag(value)
                ):
                    return self.reply(412)
                objects[key] = body
                return self.reply(200, etag=tag(body))
            if value is None:
                return self.reply(404)
            self.reply(200, value, tag(value))

    do_GET = do_PUT = do_HEAD = do_DELETE = handle_request

    def reply(self, status, data=b"", etag=None):
        self.send_response(status)
        if etag:
            self.send_header("ETag", etag)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)


token = base64.b64encode(secrets.token_bytes(32)).decode()
public_key = secrets.token_bytes(2592)
vault = hashlib.sha256(public_key).hexdigest()[:32]
root = "/v1/vaults/" + vault
approval_id = secrets.token_hex(16)
approval = "/approvals/" + approval_id
head_key = f"vaults/{vault}/head"


def bootstrap(kdf="1a0001000003041820", key=public_key, vault_id=vault):
    wire = (bytes.fromhex("86037820") + vault_id.encode() + b"\x50" + bytes(16)
            + bytes.fromhex("84" + kdf + "824c") + bytes(12)
            + bytes.fromhex("5830") + bytes(48)
            + bytes.fromhex("5920fd83590a20") + key
            + bytes.fromhex("5904c0") + bytes(1216)
            + bytes.fromhex("591213") + bytes(4627))
    return {"bootstrap": base64.b64encode(wire).decode()}


def call(method, path, data=None, headers=None, auth=True):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        base_auth = {} if (not auth or path.endswith("/request")) else {"Authorization": "Bearer " + token}
        if data is not None and not isinstance(data, bytes):
            data = json.dumps(data).encode()
        conn.request(method, path, data, {"Content-Type": "application/json", **base_auth, **(headers or {})})
        response = conn.getresponse()
        raw = response.read()
        return response.status, raw, response.headers
    finally:
        conn.close()


def check(label, actual, expected):
    print(label, actual, flush=True)
    assert actual == expected, (label, actual, expected)


class ErlSigner:
    """Thin OTP 29 crypto helper for real ML-DSA-87 agent keys and submit signatures."""

    def __init__(self):
        script = (
            'Loop = fun F() -> '
            'case io:get_line("") of '
            'eof -> ok; '
            'Line -> '
            'case string:tokens(string:trim(Line), " ") of '
            '["GEN"] -> {PK, SK} = crypto:generate_key(mldsa87, []), '
            'io:format("~s ~s~n", [base64:encode(PK), base64:encode(SK)]); '
            '["SIGN", SkB64, MsgB64] -> '
            'Sig = crypto:sign(mldsa87, none, base64:decode(MsgB64), base64:decode(SkB64)), '
            'io:format("~s~n", [base64:encode(Sig)]) '
            'end, F() end end, Loop(), halt(0).'
        )
        self.proc = subprocess.Popen(
            ["erl", "-noshell", "-eval", script],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        self.lock = threading.Lock()

    def generate(self):
        with self.lock:
            self.proc.stdin.write("GEN\n")
            self.proc.stdin.flush()
            pk, sk = self.proc.stdout.readline().strip().split(" ")
            return pk, sk

    def sign_submit(self, vault_id, req_id, expires, receipt, packet, sk):
        domain = b"droppass/remote-relay-submit/v1"
        packet_hash = hashlib.sha256(packet.encode()).hexdigest()
        payload = f"{vault_id}|{req_id}|{expires}|{receipt}|{packet_hash}".encode()
        framed = bytes([len(domain)]) + domain + payload
        with self.lock:
            self.proc.stdin.write(f"SIGN {sk} {base64.b64encode(framed).decode()}\n")
            self.proc.stdin.flush()
            return self.proc.stdout.readline().strip()

    def close(self):
        if self.proc.stdin and not self.proc.stdin.closed:
            self.proc.stdin.close()
        self.proc.wait(timeout=3)


signer = None


def pending(offset, pk=None, sk=None, vault_id=vault, req_id=approval_id, **extra):
    expires = int(time.time()) + offset
    packet = extra.pop("packet", "opaque")
    receipt = extra.pop("receipt", token)
    body = dict(expires=expires, receipt=receipt, packet=packet, **extra)
    if pk is not None:
        body["agent_pk"] = pk
    if sk is not None:
        body["agent_sig"] = signer.sign_submit(vault_id, req_id, expires, receipt, packet, sk)
    return body


default_agent_pk = base64.b64encode(secrets.token_bytes(2592)).decode()


def register_agent(base, auth_token=token, pk=None):
    sk = None
    if pk is None:
        pk, sk = signer.generate()
    status, raw, _ = call("POST", base + "/agents/codes", headers={"Authorization": "Bearer " + auth_token})
    assert status == 201, (status, raw)
    code = json.loads(raw)["code"]
    status, raw, _ = call("POST", base + "/agents/register", {"code": code, "agent_pk": pk}, auth=False)
    assert status in (200, 201), (status, raw)
    return code, pk, sk


def strip_bootstrap_check(wire):
    assert wire[0] == 0x86
    pos = 1

    def skip():
        nonlocal pos
        start = pos
        head = wire[pos]
        pos += 1
        major, ai = head >> 5, head & 0x1F
        val = ai
        if ai == 24:
            val = wire[pos]
            pos += 1
        elif ai == 25:
            val = int.from_bytes(wire[pos:pos + 2], "big")
            pos += 2
        elif ai == 26:
            val = int.from_bytes(wire[pos:pos + 4], "big")
            pos += 4
        if major in (2, 3):
            pos += val
        elif major == 4:
            for _ in range(val):
                skip()
        elif major == 5:
            for _ in range(val * 2):
                skip()
        return wire[start:pos]

    items = [skip() for _ in range(6)]
    return b"\x85" + b"".join(items[:4]) + items[5]


def controls():
    objects[head_key] = json.dumps(dict(deleted=token, generation="f"*32)).encode()
    check("retired vault", call("PUT", root + approval + "/request", pending(120, default_agent_pk))[0], 410)
    objects.clear()
    for method, route, size in [("PUT", "", 16384), ("PUT", approval + "/request", 65536),
                                ("POST", approval + "/receive", 65536), ("PUT", approval + "/response", 65536)]:
        # No body follows. A reader waiting for the declared length will time out.
        status, raw, _ = call(method, root + route, headers={"Content-Length": str(size + 1)})
        check(route + " early rejection", (status, json.loads(raw)), (413, {"error": "payload_too_large"}))
    check("chunked", call("PUT", root, headers={"Transfer-Encoding": "chunked"})[0], 413)
    check("missing vault", call("PUT", root + approval + "/request", pending(120, default_agent_pk))[0], 404)
    for invalid in [bootstrap("1a0010000103041820"), bootstrap("1920001821041820"),
                    bootstrap("19200003111820"), bootstrap("19200003041821"), bootstrap(key=b"x"*2592)]:
        check("invalid bootstrap", call("PUT", root, invalid)[0], 400)
    S3.fault = "PUT"
    status, raw, _ = call("PUT", root, bootstrap())
    check("conditional transport", (status, json.loads(raw)), (504, {"error": "outcome_unknown"}))
    S3.fault = "GET"
    status, _, headers = call("GET", root + "/bootstrap")
    check("unavailable", (status, headers.get("Retry-After")), (503, "1"))
    S3.fault = None
    status, raw, headers = call("GET", "/")
    check("asset", (status, raw, headers.get("Cache-Control")), (200, b"asset", "no-cache"))
    assert headers["ETag"].startswith('"') and headers["ETag"].endswith('"')
    check("stale validator", call("GET", "/", headers={"If-None-Match": '"stale"'})[0], 200)
    check("revalidation", call("GET", "/", headers={"If-None-Match": headers["ETag"]})[:2], (304, b""))


class WebSocket:
    """Only the short, unfragmented client messages used by this fixture."""

    def __init__(self, sock, stream):
        self.sock = sock
        self.stream = stream

    def send(self, text):
        self.frame(1, text.encode())

    def frame(self, opcode, data):
        assert len(data) <= 125
        mask = secrets.token_bytes(4)
        masked = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
        self.sock.sendall(bytes([0x80 | opcode, 0x80 | len(data)]) + mask + masked)

    def read(self, size):
        data = self.stream.read(size)
        assert len(data) == size, "truncated WebSocket frame"
        return data

    def recv(self):
        while True:
            header = self.stream.read(2)
            if not header:
                return None
            flags, size = header
            assert flags in (0x81, 0x88, 0x89, 0x8A) and size < 128
            if size == 126:
                size, = struct.unpack("!H", self.read(2))
            elif size == 127:
                size, = struct.unpack("!Q", self.read(8))
            data = self.read(size)
            if flags == 0x81:
                return data.decode()
            if flags == 0x88:
                return None
            if flags == 0x89:
                self.frame(10, data)


@contextmanager
def connect():
    key = base64.b64encode(secrets.token_bytes(16))
    guid = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock, sock.makefile("rb") as stream:
        sock.sendall((
            f"GET {root}/events HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
            "Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Version: 13\r\n"
            f"Sec-WebSocket-Key: {key.decode()}\r\n\r\n"
        ).encode())
        assert stream.readline().split()[1] == b"101"
        headers = http.client.parse_headers(stream)
        assert headers["Upgrade"].lower() == "websocket"
        assert headers["Sec-WebSocket-Accept"] == base64.b64encode(hashlib.sha1(key + guid).digest()).decode()
        yield WebSocket(sock, stream)


def redis(*args):
    # The CI service supplies Redis, but the runner need not have redis-cli.
    url = urlsplit(redis_url)
    assert url.scheme == "redis" and url.hostname and not url.username and not url.password
    with socket.create_connection((url.hostname, url.port or 6379), timeout=3) as sock, sock.makefile("rb") as stream:
        if url.path.strip("/"):
            sock.sendall(f"SELECT {int(url.path.strip('/'))}\r\n".encode())
            assert stream.readline() == b"+OK\r\n"
        # TTL and PUBLISH use only space-free ASCII fixture values.
        sock.sendall((" ".join(args) + "\r\n").encode())
        reply = stream.readline()
        assert reply.startswith(b":"), reply
        return int(reply[1:])


def events():
    full_boot = bootstrap()
    check("register", call("PUT", root, full_boot)[0], 201)
    check("same bootstrap", call("PUT", root, full_boot)[0], 200)
    # Fix 1: bootstrap auth split strips check when unauthenticated and rejects wrong bearer.
    full_wire = base64.b64decode(full_boot["bootstrap"])
    pub_expected = base64.b64encode(strip_bootstrap_check(full_wire)).decode()
    unauth_status, unauth_raw, _ = call("GET", root + "/bootstrap", auth=False)
    check("public bootstrap status", unauth_status, 200)
    unauth_wire = base64.b64decode(json.loads(unauth_raw)["bootstrap"])
    check("public bootstrap strips check", (unauth_wire[0], len(unauth_wire), json.loads(unauth_raw)["bootstrap"]),
          (0x85, len(full_wire) - 64, pub_expected))
    wrong_bearer = {"Authorization": "Bearer " + base64.b64encode(secrets.token_bytes(32)).decode()}
    check("wrong bearer bootstrap", call("GET", root + "/bootstrap", headers=wrong_bearer)[0], 401)
    auth_status, auth_raw, _ = call("GET", root + "/bootstrap")
    check("full bootstrap with bearer", (auth_status, json.loads(auth_raw)), (200, full_boot))
    # Fix 2b: agent short-code issuance requires auth, code is single-use, unregistered pk rejected.
    check("anonymous agent code", call("POST", root + "/agents/codes", auth=False)[0], 401)
    check("wrong code register", call("POST", root + "/agents/register",
          {"code": "AAAAAAAAAAAA", "agent_pk": default_agent_pk}, auth=False)[0], 403)
    check("unregistered empty pk", call("PUT", root + approval + "/request", pending(120))[0], 403)
    check("unregistered unknown pk", call("PUT", root + approval + "/request", pending(120, default_agent_pk))[0], 403)
    used_code, agent_pk, agent_sk = register_agent(root, token)
    _, other_agent_pk, other_agent_sk = register_agent(root, token)
    check("reused code register", call("POST", root + "/agents/register",
          {"code": used_code, "agent_pk": base64.b64encode(secrets.token_bytes(2592)).decode()},
          auth=False)[0], 403)
    # Fix 2b PoP: registered agent_pk without or with wrong agent_sig must be rejected with 403.
    unsigned_status, unsigned_raw, _ = call("PUT", root + approval + "/request", pending(120, agent_pk))
    check("registered pk without sig", (unsigned_status, json.loads(unsigned_raw)),
          (403, {"error": "invalid_agent_signature"}))
    wrong_sig_body = pending(120, agent_pk, other_agent_sk)
    wrong_sig_status, wrong_sig_raw, _ = call("PUT", root + approval + "/request", wrong_sig_body)
    check("registered pk with wrong sig", (wrong_sig_status, json.loads(wrong_sig_raw)),
          (403, {"error": "invalid_agent_signature"}))
    with connect() as ws:
        ws.send(token)
        check("head", json.loads(ws.recv()), {"head": 0})
        ws.send("ping")
        check("pong", json.loads(ws.recv()), {"pong": True})
        check("clock +35", call("PUT", root + approval + "/request", pending(155, agent_pk, agent_sk))[0], 400)
        check("clock +15, key still free", call("PUT", root + approval + "/request", pending(135, agent_pk, agent_sk))[0], 201)
        check("approval", json.loads(ws.recv()), {"approval": approval_id})
        fetched = json.loads(call("GET", root + approval + "/request", headers={"Authorization": "Bearer " + token})[1])
        check("relay lease hint defaults off", fetched["lease"], False)
        hinted_id = secrets.token_hex(16)
        hinted = "/approvals/" + hinted_id
        check("relay lease hint", call("PUT", root + hinted + "/request", pending(60, agent_pk, agent_sk, req_id=hinted_id, lease=True))[0], 201)
        check("relay lease hint kept", json.loads(call("GET", root + hinted + "/request",
              headers={"Authorization": "Bearer " + token})[1])["lease"], True)
        json.loads(ws.recv())
        # Free the hinted request's slot under the per-vault pending cap.
        assert call("DELETE", root + hinted + "/request", headers={"Authorization": "Bearer " + token})[0] < 300
        generation = json.loads(objects[head_key])["generation"]
        channel = f"droppass:sync:{vault}:{generation}"
        if redis_url:
            ttl = redis("TTL", f"droppass:approval:{vault}:" + approval_id)
            print("broker TTL", ttl)
            # Covers approval_seconds (120) + clock_skew_seconds (30).
            assert 120 < ttl <= 150
            check("79 byte channel", len(channel), 79)
            check("old untyped payload", redis("PUBLISH", channel, "f"*32), 1)
            check("head publication", redis("PUBLISH", channel, "head:7"), 1)
            check("typed head", json.loads(ws.recv()), {"head": 7})
        check("relay response", call("PUT", root + approval + "/response", {"packet": "answer"})[0], 200)
        dup_status, dup_raw, _ = call("PUT", root + approval + "/response", {"packet": "second"})
        check("relay duplicate response 409", (dup_status, json.loads(dup_raw)), (409, {"error": "request_already_answered"}))
        check("relay receive", call("POST", root + approval + "/receive", {"receipt": token})[:2],
              (200, b'{"packet":"answer"}'))
        S3.fault = "LIST"
        check("purge interrupted", call("DELETE", root)[0], 503)
        check("retired generation disconnected before retry", ws.recv(), None)
        S3.fault = None
        check("purge retry", call("DELETE", root)[0], 204)
        check("re-register", call("PUT", root, bootstrap())[0], 201)
    if redis_url:
        with connect() as ws:
            ws.send(token)
            check("new generation", json.loads(ws.recv()), {"head": 0})
            redis("PUBLISH", channel, "head:99")
            new = json.loads(objects[head_key])["generation"]
            assert new != generation
            redis("PUBLISH", f"droppass:sync:{vault}:{new}", "head:1")
            check("isolated generation", json.loads(ws.recv()), {"head": 1})
    check("purged generation", len(objects), 1)


def approval_limit():
    ids = [secrets.token_hex(16) for _ in range(18)]
    agents = [register_agent(root, token)[1:] for _ in range(5)]

    def request(i, base=root, agent=None):
        pk, sk = agent if agent is not None else agents[i % 4]
        return call("PUT", f"{base}/approvals/{ids[i]}/request",
                    pending(30 if i == 15 else 120, pk, sk, vault_id=base.rsplit("/", 1)[-1], req_id=ids[i]))

    with connect() as ws:
        ws.send(token)
        check("approval subscription", json.loads(ws.recv()), {"head": 0})
        # Fill agent 0 to its per-agent cap (4) before hitting the vault cap (16).
        for slot in range(4):
            idx = slot * 4
            check("pending agent 0", request(idx, agent=agents[0])[0], 201)
            check("notification agent 0", json.loads(ws.recv()), {"approval": ids[idx]})
        status, raw, headers = request(16, agent=agents[0])
        check("per-agent pending limit", (status, json.loads(raw), headers.get("Retry-After")),
              (429, {"error": "agent_rate_limited"}, "1"))
        for i in range(16):
            if i % 4 == 0:
                continue
            check("pending", request(i)[0], 201)
            check("notification", json.loads(ws.recv()), {"approval": ids[i]})
        if redis_url:
            scope = f"droppass:approval_pending:{vault}"
            check("pending count", redis("ZCARD", scope), 16)
            assert redis("PTTL", scope) >= redis("PTTL", f"droppass:approval:{vault}:{ids[0]}") > 0
        status, raw, _ = request(0)
        check("duplicate at capacity", (status, json.loads(raw)), (409, {"error": "request_already_exists"}))
        status, raw, headers = request(16, agent=agents[4])
        check("pending limit", (status, json.loads(raw), headers.get("Retry-After")),
              (429, {"error": "rate_limited"}, "1"))
        other_key = secrets.token_bytes(2592)
        other = hashlib.sha256(other_key).hexdigest()[:32]
        base = "/v1/vaults/" + other
        check("register other vault", call("PUT", base, bootstrap(key=other_key, vault_id=other))[0], 201)
        other_agent = register_agent(base, token)[1:]
        check("independent capacity", request(16, base, agent=other_agent)[0], 201)
        ws.send("ping")
        check("no rejected notification", json.loads(ws.recv()), {"pong": True})
        check("release slot", call("PUT", f"{root}/approvals/{ids[0]}/response", {"packet": "answer"})[0], 200)
        if redis_url:
            check("released before collection", redis("ZCARD", scope), 15)
        auth = {"Authorization": "Bearer " + token}
        answered = f"{root}/approvals/{ids[0]}"
        check("preserve reply", call("DELETE", answered + "/request", headers=auth)[0], 410)
        check("collect preserved reply", call("POST", answered + "/receive", {"receipt": token})[:2],
              (200, b'{"packet":"answer"}'))
        check("retry", request(16, agent=agents[0])[0], 201)
        check("retry notification", json.loads(ws.recv()), {"approval": ids[16]})

        discard = f"{root}/approvals/{ids[1]}"
        check("anonymous discard", call("DELETE", discard + "/request")[0], 401)
        wrong = {"Authorization": "Bearer " + base64.b64encode(secrets.token_bytes(32)).decode()}
        check("wrong bearer", call("DELETE", discard + "/request", headers=wrong)[0], 401)
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
        try:
            conn.request("POST", discard + "/receive", json.dumps({"receipt": token}),
                         {"Content-Type": "application/json"})
            assert not select.select([conn.sock], [], [], 0.1)[0], "receive should be waiting"
            check("discard pending", call("DELETE", discard + "/request", headers=auth)[:2], (200, b"null"))
            check("wake receiver", conn.getresponse().status, 410)
        finally:
            conn.close()
        if redis_url:
            check("discard released slot", redis("ZCARD", scope), 15)
        check("discard replay", request(1)[0], 409)
        check("already consumed", call("DELETE", discard + "/request", headers=auth)[0], 410)
        check("after discard", request(17, agent=agents[1])[0], 201)
        check("after discard notification", json.loads(ws.recv()), {"approval": ids[17]})


def compact():
    # Seed a large checkpoint so automatic compaction stays idle during measurement.
    h = json.loads(objects[head_key])
    prefix = f"vaults/{vault}/objects/{h['generation']}"
    h["snapshot"] = {"id": "b"*32, "through": 0, "bytes": 1000000}
    objects[prefix + "/snapshot/" + "b"*32] = b'{"records":[],"through":0,"tombstones":{}}'
    objects[head_key] = json.dumps(h).encode()

    def append(i, mutation):
        body = dict(after=i, operation=secrets.token_hex(16), mutations=[mutation])
        check("append", call("POST", root + "/append", body)[0], 200)

    def snapshot():
        check("snapshot", call("POST", root + "/compact", {"snapshot": secrets.token_hex(16)})[0], 200)

    def put(i):
        return dict(record=dict(item=f"{i:032x}", field=None), timestamp=i, ciphertext="YQ==")

    for i in range(8):
        append(i, put(i))
    item = "0"*32
    blob = prefix + "/blob/" + item + "/" + "c"*64
    objects[blob] = b"opaque"
    S3.fault = "DELETE"
    append(8, {"delete": item})
    snapshot()
    check("failed cleanup persisted", json.loads(objects[head_key])["pending_tombstone_cleanup"], [item])
    S3.fault = None
    snapshot()
    check("cleanup recovered", json.loads(objects[head_key])["pending_tombstone_cleanup"], [])
    assert blob not in objects
    append(9, put(9))
    calls.clear()
    snapshot()
    check("delta GETs", [p.rsplit("/", 1)[1] for m, p in calls if m == "GET" and "/log/" in p], ["10"])
    check("historical tombstone LISTs", sum(m == "LIST" for m, _ in calls), 0)
    check("live records", len(json.loads(call("GET", root + "/pull?after=0")[1])["snapshot"]["records"]), 8)
    calls.clear()
    large = put(10)
    large["ciphertext"] = base64.b64encode(bytes(70000)).decode()
    check("delete", call("DELETE", root)[0], 204)
    check("pre-delete HEADs", sum(m == "HEAD" for m, _ in calls), 0)
    check("8 MiB KDF", call("PUT", root, bootstrap("19200002011820"))[0], 201)
    append(0, large)


def reclaim():
    item, field = secrets.token_hex(16), secrets.token_hex(16)
    prefix = f"vaults/{vault}/objects/{json.loads(objects[head_key])['generation']}"
    routes = []
    for after, data in enumerate((b"old", b"new"), 1):
        digest = hashlib.sha256(data).hexdigest()
        route = f"/blob/{item}/{digest}"
        routes.append(route)
        check("upload", call("PUT", root + route, data)[0], 204)
        mutation = dict(record=dict(item=item, field=field), timestamp=after, blob=digest)
        body = dict(after=after, operation=secrets.token_hex(16), mutations=[mutation])
        check("link", call("POST", root + "/append", body)[0], 200)
    for _ in range(3):
        status = call("POST", root + "/compact", {"snapshot": secrets.token_hex(16)})[0]
        if status != 409:
            break
    check("compact replacement", status, 200)
    check("grace", call("GET", root + routes[0])[:2], (200, b"old"))
    deadline = time.monotonic() + 3
    while time.monotonic() < deadline:
        with lock:
            if prefix + routes[0] not in objects and not json.loads(objects[head_key])["retired_blobs"]:
                break
        time.sleep(0.02)
    check("idle reclaim", call("GET", root + routes[0])[0], 404)
    assert prefix + routes[0] not in objects
    check("sweep completed", json.loads(objects[head_key])["retired_blobs"], [])
    check("winner", call("GET", root + routes[1])[:2], (200, b"new"))

    # Model a restart after the delete fence was published.
    with lock:
        h = json.loads(objects[head_key])
        old = routes[0].split("/")[-1]
        h["retired_blobs"] = [dict(item=item, digest=old, state="deleting")]
        objects[head_key] = json.dumps(h).encode()
    status, raw, headers = call("PUT", root + routes[0], b"old")
    check("fenced upload", (status, json.loads(raw), headers["Retry-After"]),
          (503, {"error": "storage_unavailable"}, "1"))
    assert prefix + routes[0] not in objects
    objects[prefix + routes[0]] = b"old"
    mutation = dict(record=dict(item=item, field=field), timestamp=4, blob=old)
    body = dict(after=3, operation=secrets.token_hex(16), mutations=[mutation])
    status, raw, _ = call("POST", root + "/append", body)
    check("fenced append", (status, json.loads(raw)), (409, {"error": "missing_blob"}))
    check("pull recovery", call("GET", root + "/pull?after=3")[0], 200)
    deadline = time.monotonic() + 3
    while time.monotonic() < deadline and json.loads(objects[head_key])["retired_blobs"]:
        time.sleep(0.02)
    check("recovered", json.loads(objects[head_key])["retired_blobs"], [])
    assert prefix + routes[0] not in objects


def leases():
    generation = json.loads(objects[head_key])["generation"]
    claim_token = secrets.token_bytes(32)
    share = secrets.token_bytes(32)
    verifier = base64.b64encode(hashlib.sha256(claim_token).digest()).decode()
    encoded_share = base64.b64encode(share).decode()
    lease_id = secrets.token_hex(16)
    route = root + "/leases/" + lease_id
    key = f"vaults/{vault}/objects/{generation}/lease/{lease_id}"

    def body(expires, **extra):
        return dict(verifier=verifier, share=encoded_share, expires=expires, **extra)

    def claim(token=claim_token):
        status, raw, _ = call("POST", route + "/claim", {"claim_token": base64.b64encode(token).decode()},
                              headers={"Authorization": "Bearer invalid"})
        return status, json.loads(raw) if raw else None

    check("lease invalid ID", call("PUT", root + "/leases/xyz", body(None))[0], 400)
    check("lease bearer", call("PUT", route, body(None), headers={"Authorization": "Bearer " + base64.b64encode(bytes(32)).decode()})[0], 401)
    check("lease short half", call("PUT", route, dict(body(None), share=base64.b64encode(bytes(31)).decode()))[0], 400)
    check("lease past deadline", call("PUT", route, body(int(time.time()) - 1))[0], 400)
    check("lease body limit", call("PUT", route, headers={"Content-Length": "1025"})[0], 413)
    deadline = int(time.time()) + 60
    check("lease create", call("PUT", route, body(deadline))[0], 201)
    check("lease stored fields", sorted(json.loads(objects[key])), ["expires", "share", "v", "verifier"])
    assert base64.b64encode(claim_token).decode() not in objects[key].decode()
    check("lease no overwrite", call("PUT", route, body(None))[0], 409)
    check("lease claim", claim(), (200, {"share": encoded_share, "expires": deadline}))
    check("lease wrong token", claim(secrets.token_bytes(32))[0], 410)
    check("lease short token", call("POST", route + "/claim", {"claim_token": "AAAA"})[0], 400)
    check("lease kept after wrong token", key in objects, True)
    check("lease extend", call("PATCH", route, {"expires": deadline + 600})[0], 200)
    check("lease extended claim", claim()[1]["expires"], deadline + 600)
    check("lease no deadline", call("PATCH", route, {"expires": None})[0], 200)
    check("lease unbounded claim", claim()[1]["expires"], None)
    check("lease shorten to past", call("PATCH", route, {"expires": int(time.time()) - 1})[0], 204)
    check("lease erased by shortening", key in objects, False)
    check("lease claim after erase", claim(), (410, {"error": "lease_unavailable"}))
    check("lease patch missing", call("PATCH", route, {"expires": None})[0], 404)
    check("lease recreate", call("PUT", route, body(None))[0], 201)
    check("lease delete", call("DELETE", route)[0], 204)
    check("lease erased by delete", key in objects, False)
    check("lease delete idempotent", call("DELETE", route)[0], 204)
    # A deadline that passed while no owner was online is enforced and erased on claim.
    objects[key] = json.dumps(dict(v=1, verifier=verifier, share=encoded_share, expires=int(time.time()) - 5)).encode()
    check("lease lazy expiry", claim(), (410, {"error": "lease_expired"}))
    check("lease erased on expiry", key in objects, False)
    # An expired half is never revived by a later extension.
    objects[key] = json.dumps(dict(v=1, verifier=verifier, share=encoded_share, expires=int(time.time()) - 5)).encode()
    check("lease patch cannot revive", call("PATCH", route, {"expires": None})[:2], (410, b'{"error":"lease_expired"}'))
    check("lease erased by expired patch", key in objects, False)
    check("lease before vault deletion", call("PUT", route, body(None))[0], 201)
    check("vault deletion", call("DELETE", root)[0], 204)
    check("vault deletion erased lease", [k for k in objects if "/lease/" in k], [])
    check("lease after vault deletion", claim(), (404, {"error": "vault_not_found"}))
    check("lease patch after vault deletion", json.loads(call("PATCH", route, {"expires": None})[1]), {"error": "vault_not_found"})


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


@contextmanager
def broker(enabled):
    if not enabled:
        yield None
        return
    chosen = free_port()
    with tempfile.TemporaryDirectory() as tmp, subprocess.Popen(
        ["redis-server", "--bind", "127.0.0.1", "--port", str(chosen),
         "--save", "", "--appendonly", "no", "--dir", tmp], stdout=subprocess.DEVNULL
    ) as proc:
        try:
            deadline = time.monotonic() + 3
            while time.monotonic() < deadline and proc.poll() is None:
                try:
                    with socket.create_connection(("127.0.0.1", chosen), timeout=3):
                        break
                except OSError:
                    time.sleep(0.05)
            else:
                raise AssertionError("Redis startup")
            yield chosen
        finally:
            if proc.poll() is None:
                proc.terminate()


def run():
    global port, signer
    port = free_port()
    signer = ErlSigner()
    try:
        with ThreadingHTTPServer(("127.0.0.1", 0), S3) as s3, tempfile.TemporaryDirectory() as web:
            threading.Thread(target=s3.serve_forever, daemon=True).start()
            Path(web, "index.html").write_bytes(b"asset")
            env = dict(os.environ, DROPPASS_STORAGE="s3://fixture", DROPPASS_PORT=str(port),
                       DROPPASS_BLOB_RECLAIM_GRACE_SECONDS="1", DROPPASS_BIND="127.0.0.1", DROPPASS_WEB_ROOT=web,
                       DROPPASS_S3_ENDPOINT=f"http://127.0.0.1:{s3.server_port}",
                       DROPPASS_S3_REGION="us-east-1", DROPPASS_S3_ACCESS_KEY_ID="fixture",
                       DROPPASS_S3_SECRET_ACCESS_KEY="fixture", DROPPASS_REDIS_URL=redis_url or "")
            # Invoke gleam run's generated entry directly so we own the BEAM PID.
            command = ["erl", "-noshell", "-pa", *map(str, Path("build/dev/erlang").glob("*/ebin")),
                       "-eval", "droppass@@main:run(droppass)"]
            with subprocess.Popen(command, env=env) as child:
                try:
                    deadline = time.monotonic() + 10
                    while time.monotonic() < deadline and child.poll() is None:
                        try:
                            if call("GET", "/healthz")[0] == 200:
                                break
                        except OSError:
                            time.sleep(0.05)
                    else:
                        raise AssertionError("Mist startup")
                    controls()
                    events()
                    approval_limit()
                    compact()
                    reclaim()
                    leases()
                finally:
                    if child.poll() is None:
                        child.terminate()
                    s3.shutdown()
    finally:
        signer.close()

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--redis", action="store_true", help="start a private redis-server and check Pub/Sub")
    group.add_argument("--redis-url", help="use an existing unauthenticated redis://host:port[/db] test service")
    args = parser.parse_args()
    with broker(args.redis) as redis_port:
        redis_url = f"redis://127.0.0.1:{redis_port}" if redis_port else args.redis_url
        run()
