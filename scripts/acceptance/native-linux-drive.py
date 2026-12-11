"""Control an isolated Xvfb session for packaged native Droppass acceptance."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

evidence = Path(sys.argv[1]).resolve()
evidence.mkdir(exist_ok=True)
vault = tempfile.TemporaryDirectory(prefix="dp-native-", dir="/tmp")
os.environ["DROPPASS_DATA_DIR"] = vault.name
desktop = Path(sys.argv[2]).resolve()
cli = Path(sys.argv[3]).resolve()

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
        stop(app)
        stop(wm)
