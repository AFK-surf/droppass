"""Validate the desktop capture command using native Farview and a local page."""
import http.server
import os
import pathlib
import shlex
import subprocess
import sys
import tempfile
import threading


class Fixture(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        body = b"<h1>Capture fixture</h1><script>localStorage.setItem('fixture','fixture-storage')</script>"
        self.send_response(200)
        self.send_header("Content-Type", "text/html")
        self.send_header("Set-Cookie", "fixture=fixture-secret; HttpOnly; SameSite=Lax; Path=/")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def main():
    binaries = pathlib.Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix="dp-capture-", dir="/tmp") as directory:
        root = pathlib.Path(directory)
        helpers = root / "farview"
        helpers.mkdir()
        host = helpers / "pion-host"
        host.write_text(f"#!/bin/sh\nexec {shlex.quote(str(binaries / 'pion-host'))} \"$@\"\n")
        host.chmod(0o700)
        script = root / "capture-actions.txt"
        screenshot = root / "capture.png"
        script.write_text(f"shot {screenshot}\nclick_xy 882 -24 save\n")
        app = helpers / "pion-app"
        app.write_text("#!/bin/sh\n"
                       f"export FV_APP_UX={shlex.quote(str(script))}\n"
                       f"export FV_APP_SHOT={shlex.quote(str(screenshot))} FV_APP_W=960 FV_APP_H=640\n"
                       f"exec {shlex.quote(str(binaries / 'pion-app'))} \"$@\"\n")
        app.chmod(0o700)
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Fixture) as site:
            worker = threading.Thread(target=site.serve_forever)
            worker.start()
            try:
                env = dict(os.environ, DROPPASS_DATA_DIR=str(root / "vault-fixture"),
                           DROPPASS_FARVIEW_DIR=str(helpers),
                           DROPPASS_CAPTURE_FIXTURE_URL=f"http://127.0.0.1:{site.server_port}/")
                subprocess.run([env["PIONC"], "test", "apps/vault", "--filter",
                                "native Farview capture persists isolated state as a vault blob"],
                               env=env, check=True, timeout=120)
            finally:
                site.shutdown()
                worker.join()


if __name__ == "__main__":
    main()
