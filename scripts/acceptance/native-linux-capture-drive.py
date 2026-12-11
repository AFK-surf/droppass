"""Control an isolated Xvfb session for packaged native Droppass acceptance."""
import json
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Thread
import time

evidence = Path(sys.argv[1]).resolve()
evidence.mkdir(exist_ok=True)
vault = tempfile.TemporaryDirectory(prefix="dp-native-", dir="/tmp")
os.environ["DROPPASS_DATA_DIR"] = vault.name
desktop = Path(sys.argv[2]).resolve()
cli = Path(sys.argv[3]).resolve()

class CaptureFixture(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path == "/":
            time.sleep(3.2)
        body = b"<h1>Local capture fixture</h1><script>localStorage.setItem('fixture','fixture-storage')</script>"
        self.send_response(200)
        self.send_header("Content-Type", "text/html")
        self.send_header("Set-Cookie", "fixture=fixture-secret; HttpOnly; Path=/")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

site = ThreadingHTTPServer(("127.0.0.1", 49639), CaptureFixture)
Thread(target=site.serve_forever, daemon=True).start()

def run(*args, **kwargs):
    return subprocess.run(args, check=True, timeout=10, **kwargs)

def snapshot(name):
    run("ffmpeg", "-loglevel", "error", "-threads", "1", "-f", "x11grab", "-video_size",
        "1440x1000", "-i", os.environ["DISPLAY"], "-frames:v", "1", "-y", str(evidence / (name + ".png")))

def stop(p):
    if p is not None and p.pid > 0 and p.poll() is None:
        p.terminate()
        try:
            p.wait(timeout=5)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()

with (evidence / "desktop.log").open("w") as log:
    wm = subprocess.Popen(["openbox"], stdout=log, stderr=log)
    app = None
    request_process = None
    try:
        app = subprocess.Popen([str(desktop)], stdout=log, stderr=log)
        names = "Droppass"
        result = run("xdotool", "search", "--sync", "--onlyvisible", "--pid", str(app.pid), "--name", names, capture_output=True)
        window = result.stdout.decode().splitlines()[0]
        run("xdotool", "windowmove", window, "0", "0", "windowsize", window, "1280", "900")
        run("xdotool", "windowactivate", "--sync", window)
        time.sleep(0.6)
        snapshot("start")
        deadline = time.monotonic() + 420
        next_index = 1
        while time.monotonic() < deadline:
            request = evidence / f"action-{next_index}.json"
            if not request.exists():
                if app.poll() is not None:
                    raise SystemExit(f"Droppass exited with status {app.returncode}")
                time.sleep(0.1)
                continue
            result = evidence / f"result-{next_index}.txt"
            with result.open("w") as out:
                for kind, *args in json.loads(request.read_text()):
                    if kind == "done":
                        raise SystemExit(0)
                    if kind == "shot":
                        time.sleep(0.3)
                        snapshot(args[0])
                    elif kind == "x":
                        run("xdotool", *args, stdout=out, stderr=out)
                    elif kind == "tree":
                        run("xwininfo", "-root", "-tree", stdout=out)
                    elif kind == "cli":
                        result_cli = subprocess.run([str(cli), *args], timeout=8, capture_output=True, text=True)
                        print(f"exit={result_cli.returncode}", result_cli.stdout, result_cli.stderr, file=out)
                    elif kind == "cli-start":
                        assert request_process is None
                        request_process = subprocess.Popen([str(cli), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                    elif kind == "check-capture":
                        stdout, stderr = request_process.communicate(timeout=12)
                        assert request_process.returncode == 0, stderr
                        raw = json.loads(stdout)["storage_state"]
                        state = json.loads(raw)
                        assert any(cookie["name"] == "fixture" and cookie["value"] == "fixture-secret" and cookie["httpOnly"]
                                   for cookie in state["cookies"])
                        assert any(value == {"name": "fixture", "value": "fixture-storage"}
                                   for entry in state["origins"] for value in entry["localStorage"])
                        print("Website Browser Login saved the synthetic cookie and localStorage, and CLI read the stored blob", file=out)
                    elif kind == "settings":
                        print([str(path.relative_to(vault.name)) for path in Path(vault.name).rglob("*")], file=out)
                    elif kind == "sleep":
                        time.sleep(float(args[0]))
                    else:
                        raise ValueError(kind)
                print("actions complete", file=out)
            next_index += 1
        raise TimeoutError("No completion command for isolated desktop verification")
    finally:
        stop(request_process)
        stop(app)
        stop(wm)
        site.shutdown()
        site.server_close()
