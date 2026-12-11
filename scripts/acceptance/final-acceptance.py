"""Verify release inputs and run the existing suites against installed artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as payload:
        for chunk in iter(lambda: payload.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def paths(parser):
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--server", type=Path, required=True, help="Installed server executable")
    parser.add_argument("--minio", type=Path, required=True)
    parser.add_argument("--redis-url", required=True, help="URL of fresh isolated Redis")
    parser.add_argument("--web-origin", required=True, help="Final Web assets on the isolated release server")
    parser.add_argument("--chromium", type=Path, required=True)
    parser.add_argument("--asset", type=Path, action="append", default=[], help="Downloaded installer or release asset")


def run(args):
    repo = args.repo.resolve()
    revision = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if revision != args.revision:
        raise SystemExit("The test source must match the full release revision")
    args.evidence.mkdir(parents=True, exist_ok=False)
    inputs = [args.cli, args.server, args.minio, *args.asset]
    evidence = {
        "revision": revision,
        "files": [{"name": path.name, "sha256": file_digest(path)} for path in inputs],
    }
    (args.evidence / "inputs.json").write_text(json.dumps(evidence, indent=2) + "\n")
    stages = [
        ("cli-version", [str(args.cli.resolve()), "version"]),
        ("minio", [sys.executable, str(repo / "server/test/s3_sync.py"),
                   str(args.server.resolve()), str(args.minio.resolve()), "--redis-url", args.redis_url]),
        ("browser", ["node", str(repo / "scripts/web-e2e.mjs"), args.web_origin,
                     str(args.chromium.resolve()), str(args.cli.resolve())]),
    ]
    results = {}
    for name, command in stages:
        with (args.evidence / f"{name}.log").open("wb") as log:
            try:
                results[name] = subprocess.run(command, cwd=repo, stdout=log, stderr=subprocess.STDOUT,
                                               env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1")).returncode
            except OSError as error:
                log.write((str(error) + "\n").encode())
                results[name] = 127
    (args.evidence / "automated-results.json").write_text(json.dumps(results, indent=2) + "\n")
    return int(any(code != 0 for code in results.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    paths(parser)
    raise SystemExit(run(parser.parse_args()))
