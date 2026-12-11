"""Exercise the installed Farview helpers against a local synthetic website."""
import json
import os
from pathlib import Path
import secrets
import shutil
import select
import socket
import subprocess
import sys
import tempfile
import time
import threading

from importlib.machinery import SourceFileLoader

Fixture = SourceFileLoader("capture_fixture", "new/scripts/browser-capture-fixture.py").load_module()

class TimedFixture(Fixture.Fixture):
    def do_GET(self):
        if self.path == "/":
            time.sleep(float(os.environ.get("DROPPASS_CAPTURE_PAGE_DELAY", "0")))
        super().do_GET()

def relay_viewer(target_port, delay):
    listener = socket.socket()
    listener.bind(("127.0.0.1", 0))
    listener.listen()
    def serve():
        with listener, listener.accept()[0] as client:
            with socket.create_connection(("127.0.0.1", target_port), timeout=10) as host:
                host.settimeout(None)
                def upstream():
                    try:
                        while True:
                            data = client.recv(65536)
                            if not data:
                                break
                            host.sendall(data)
                    except OSError:
                        pass
                threading.Thread(target=upstream, daemon=True).start()
                ack = host.recv(1)
                print(f"Relay saw host acknowledgement {ack!r}", flush=True)
                client.sendall(ack)
                if delay:
                    time.sleep(delay)
                try:
                    data = host.recv(65536)
                    print(f"Relay saw {len(data)} post-auth bytes", flush=True)
                    while data:
                        client.sendall(data)
                        data = host.recv(65536)
                except OSError:
                    pass
    port = listener.getsockname()[1]
    threading.Thread(target=serve, daemon=True).start()
    return port


host_bundle = Path(sys.argv[1]).resolve()
app_bundle = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else host_bundle
with tempfile.TemporaryDirectory(prefix="dp-fv-") as scratch, socket.socket() as result:
    root = Path(scratch)
    result.bind(("127.0.0.1", 0))
    result.listen()
    result.settimeout(100)
    token = secrets.token_hex(32)
    script = root / "actions.txt"
    screenshot = root / "capture.png"
    script.write_text(f"shot {screenshot}\nclick_xy 882 -24 save\n")
    with Fixture.http.server.ThreadingHTTPServer(("127.0.0.1", 0), TimedFixture) as site:
        threading.Thread(target=site.serve_forever, daemon=True).start()
        processes = []
        def start(name, *args, env=None, stdout=subprocess.PIPE):
            bundle = host_bundle if name == "pion-host" else app_bundle
            p = subprocess.Popen([bundle / name, *args], stdin=subprocess.PIPE,
                                 stdout=stdout, env=env)
            processes.append(p)
            p.stdin.write((token + "\n").encode())
            p.stdin.close()
            return p
        try:
            host = start("pion-host", "--capture-tab", "0", str(result.getsockname()[1]),
                         str(root), f"http://127.0.0.1:{site.server_port}/")
            assert select.select([host.stdout], [], [], 45)[0], "packaged host did not report a port"
            port = json.loads(host.stdout.readline())["port"]
            if os.environ.get("DROPPASS_CAPTURE_PROBE") == "1":
                with socket.create_connection(("127.0.0.1", port), timeout=10) as viewer:
                    viewer.sendall(token.encode())
                    ack = viewer.recv(1)
                    print(f"Authenticated loopback acknowledgement: {ack!r}", flush=True)
                    if ack == b"1":
                        viewer.settimeout(4)
                        chunks = []
                        try:
                            while True:
                                packet = viewer.recv(65536)
                                if not packet:
                                    break
                                chunks.append(packet)
                        except socket.timeout:
                            pass
                        data = b"".join(chunks)
                        print(f"Viewer received {len(data)} bytes; frame prefix {data[:240]!r}", flush=True)
                return_code = host.poll()
                print(f"Host exit while probing: {return_code}", flush=True)
                sys.exit(0 if ack == b"1" else 1)
            print("Packaged Farview host reported its loopback tab port", flush=True)
            if "DROPPASS_CAPTURE_RELAY_DELAY" in os.environ:
                port = relay_viewer(port, float(os.environ["DROPPASS_CAPTURE_RELAY_DELAY"]))
            time.sleep(float(os.environ.get("DROPPASS_CAPTURE_APP_DELAY", "0")))
            logs = (root / "app.log").open("w")
            start("pion-app", "--capture-window", stdout=logs, env={
                **os.environ,
                "FV_APP_PORT": str(port), "FV_PROFILE_DIR": str(root), "FV_STATE_DIR": str(root),
                "FV_APP_UX": str(script), "FV_APP_SHOT": str(screenshot),
                "FV_APP_W": "960", "FV_APP_H": "640",
            })
            with result.accept()[0] as conn:
                conn.settimeout(45)
                with conn.makefile("r") as stream:
                    assert stream.readline().rstrip("\n") == token, "invalid capture token"
                    assert stream.readline().rstrip("\n") == "save", "capture did not report save"
                    state = json.load(stream)
            assert any(c["name"] == "fixture" and c["value"] == "fixture-secret" and c["httpOnly"]
                       for c in state["cookies"])
            assert any(item == {"name": "fixture", "value": "fixture-storage"}
                       for origin in state["origins"] for item in origin["localStorage"])
            if evidence := os.environ.get("DROPPASS_CAPTURE_EVIDENCE"):
                shutil.copyfile(screenshot, evidence)
            print("Packaged Farview window returned the synthetic HttpOnly cookie and localStorage")
        finally:
            for proc in reversed(processes):
                if proc.poll() is None:
                    proc.terminate()
            for proc in reversed(processes):
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
            if (root / "app.log").exists():
                print((root / "app.log").read_text()[-6000:])
            if screenshot.exists():
                
                if len(sys.argv) == 4:
                    shutil.copyfile(screenshot, sys.argv[3])
            site.shutdown()
