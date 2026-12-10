import http.server
import json
import os
import subprocess
import threading
import tempfile
from urllib.parse import parse_qs, urlparse

class Issuer(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        assert self.path == "/backend-api/wham/usage"
        assert self.headers["Authorization"] == "Bearer fresh-access"
        assert self.headers["ChatGPT-Account-Id"] == "fixture-account"
        self.reply(dict(plan_type="pro", rate_limit=dict(primary_window=dict(used_percent=25)),
                        credits=dict(has_credits=True, balance=7)))

    def do_POST(self):
        assert self.path == "/oauth/token"
        assert self.headers.get_content_type() == "application/x-www-form-urlencoded"
        data = parse_qs(self.rfile.read(int(self.headers["Content-Length"])).decode())
        assert data["client_id"] == ["fixture-client"]
        if data["grant_type"] == ["authorization_code"]:
            assert data["code"] == ["fixture-code"]
            callback = urlparse(data["redirect_uri"][0])
            assert callback.scheme == "http" and callback.hostname == "127.0.0.1"
            assert callback.port and callback.path == "/auth/callback"
            assert len(data["code_verifier"][0]) == 43
            result = dict(access_token="initial-access", refresh_token="fixture-refresh", id_token="fixture-identity")
        else:
            assert data["grant_type"] == ["refresh_token"]
            assert data["refresh_token"] == ["fixture-refresh"]
            result = dict(access_token="fresh-access", refresh_token="rotated-refresh")
        self.reply(result)

    def reply(self, result):
        body = json.dumps(result).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Issuer) as server:
    worker = threading.Thread(target=server.serve_forever)
    worker.start()
    try:
        with tempfile.TemporaryDirectory(prefix="dp-codex-") as directory:
            env = {**os.environ, "DROPPASS_CODEX_TEST_ISSUER": f"http://127.0.0.1:{server.server_port}",
                   "DROPPASS_CODEX_FIXTURE_DIR": directory}
            subprocess.run([env["PIONC"], "test", "apps/vault", "--filter",
                            "Codex connects through a browser callback and reads usage from the local issuer"], env=env, check=True)
    finally:
        server.shutdown()
        worker.join()
