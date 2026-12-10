import http.server
import json
import os
import subprocess
import threading


class Provider(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path == "/user":
            assert self.headers["Authorization"] == "Bearer fixture"
            assert self.headers["X-GitHub-Api-Version"] == "2022-11-28"
            assert self.headers["x-api-key"] is None
            self.reply(200, {"login": "fixture-user"}, {"X-OAuth-Scopes": "repo, read:user"})
        elif self.path == "/v1/models?limit=1000":
            assert self.headers["x-api-key"] == "fixture"
            assert self.headers["anthropic-version"] == "2023-06-01"
            assert self.headers["Authorization"] is None
            self.reply(401, {"error": "fixture rejection"})
        else:
            assert self.headers["Authorization"] == "Bearer fixture"
            responses = {
                "/v1/models": {"data": [{"id": "model-b"}, {"id": "model-a"}]},
                "/v1/me": {"name": "Fixture organization"},
                "/v1/users/me": {"name": "Fixture integration", "bot": {"workspace_name": "Test space"}},
                "/v1/users?page_size=1": {"results": []},
                "/v2/user": {"user": {"username": "fixture-vercel", "email": "lin@example.com"}},
                "/v5/user/tokens": {"tokens": [{"suffix": "ixture", "scopes": [{"type": "team"}]}]},
                "/api/0/auth/": {"user": {"name": "Fixture Sentry"}, "scopes": ["project:read"]},
            }
            if self.path.startswith("/v1/users"):
                assert self.headers["Notion-Version"] == "2022-06-28"
            self.reply(200, responses[self.path])

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        if self.path == "/graphql":
            assert self.headers["Authorization"] == "fixture"
            assert "viewer" in body["query"]
            self.reply(200, {"errors": [{"message": "`read` required"}]})
        else:
            assert self.path == "/v1/search"
            assert self.headers["Authorization"] == "Bearer fixture"
            assert self.headers["Notion-Version"] == "2022-06-28"
            assert body["page_size"] == 100
            self.reply(200, {"results": [{"id": "fixture-page"}], "has_more": True})

    def reply(self, status, body, headers=None):
        encoded = json.dumps(body).encode()
        self.send_response(status)
        for key, value in (headers or {}).items():
            self.send_header(key, value)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(encoded)))
        self.end_headers()
        self.wfile.write(encoded)


with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Provider) as server:
    worker = threading.Thread(target=server.serve_forever)
    worker.start()
    try:
        env = {**os.environ, "DROPPASS_TEST_PROVIDER": f"http://127.0.0.1:{server.server_port}"}
        subprocess.run(
            [env["PIONC"], "test", "apps/vault", "--filter",
             "provider inspection sends only the credential header required by each provider"],
            env=env,
            check=True,
        )
    finally:
        server.shutdown()
        worker.join()
