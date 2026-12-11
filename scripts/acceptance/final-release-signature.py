"""Exercise the shipped verification paths with an isolated ML-DSA test key."""
import base64
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading

repo, fixture = [Path(value).resolve() for value in sys.argv[1:]]
fixture.mkdir(exist_ok=False)
seed = os.urandom(32)
env = dict(os.environ, DROPPASS_RELEASE_SIGNING_SEED_B64=base64.b64encode(seed).decode())
pion = env["PIONC"]

def run(*command, check=True, process_env=env):
    result = subprocess.run(command, cwd=repo, env=process_env, capture_output=True, text=True)
    if check and result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        result.check_returncode()
    return result

signer = repo / "scripts/release/signer"
keytool = signer.parent / "fixture-public-key"
(keytool / "src").mkdir(parents=True, exist_ok=True)
dependency = next(line for line in (repo / "packages/core/pion.toml").read_text().splitlines()
                  if line.startswith("mldsa87 = "))
(keytool / "pion.toml").write_text(f"""[package]
name = "droppass_fixture_key"
version = "0.0.1"
[dependencies]
base64 = {{ git = "https://github.com/AFK-surf/pion-packages.git", tag = "base64-v0.1.2", subdir = "packages/base64" }}
{dependency}
os = {{ std = true }}
""")
(keytool / "src/main.pion").write_text('''import "mldsa87"
import "base64"
import "os"
pub fn main(world : World) -> Int {
  guard base64::decode(env_get(world, "DROPPASS_RELEASE_SIGNING_SEED_B64").unwrap_or("")) is Ok(seed) else { return 1 }
  guard mldsa87::keygen(seed) is Ok((key, _)) else { return 1 }
  let _ = os::stdout_write_str(world, base64::encode(key) + "\\n")
  0
}
''')
keybin = fixture / "public-key"
run(pion, "build", str(keytool), "-o", str(keybin))
key = run(str(keybin)).stdout.strip()
run(sys.executable, "scripts/release/distribution.py", "release-key",
    process_env=dict(env, DROPPASS_RELEASE_PUBLIC_KEY_B64=key))
cli = fixture / "droppass"
signature_tool = fixture / "signer"
run(pion, "build", "apps/cli", "-o", str(cli))
run(pion, "build", str(signer), "-o", str(signature_tool))
good, bad = [fixture / name for name in ("good", "bad")]
good.mkdir()
bad.mkdir()
archive = good / "Droppass-8.0.0-macos-arm64.dmg"
archive.write_bytes(b"isolated updater fixture")
asset = {"file": archive.name, "size": archive.stat().st_size,
         "sha256": hashlib.sha256(archive.read_bytes()).hexdigest()}
manifest = good / "latest.json"
manifest.write_text(json.dumps({"version": "8.0.0", "platforms": {"macos-arm64": asset},
                                "archives": {archive.name: asset}}))
signed = good / "latest.json.sig"
run(str(signature_tool), str(manifest), str(signed))
(bad / manifest.name).write_text(manifest.read_text().replace("8.0.0", "9.0.0", 1))
shutil.copyfile(signed, bad / signed.name)
verified = run(str(cli), "verify-release", str(manifest), str(signed), str(archive))
rejected = run(str(cli), "verify-release", str(bad / manifest.name), str(signed), str(archive), check=False)
assert "Verified " in verified.stdout
assert rejected.returncode != 0 and "signature did not verify" in rejected.stderr
print("CLI accepted the authentic manifest and refused the altered bytes", flush=True)

class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=fixture, **kwargs)
server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
# Permit local fixture transport only in the disposable source checkout.
# The production HTTPS policy and verification path remain unchanged.
updater = repo / "apps/vault/src/desktop_update.pion"
source = updater.read_text()
line = '  let req = fetch::minimal("GET", url)\n'
option = '  if url.starts_with("http://127.0.0.1:") { fetch::allow_http(req) }\n'
if option not in source:
    assert source.count(line) == 1
    updater.write_text(source.replace(line, line + option))
test_source = repo / "apps/vault/src/release_fixture_test.pion"
test_source.write_text('''test "Desktop updater checks signed manifest bytes before using release metadata" (world : World) {
  let origin = env_get(world, "DROPPASS_FIXTURE_ORIGIN").unwrap_or("")
  match check_desktop_update(world, (0L, 0L, 0L), origin + "/good") {
    Ok(Some(update)) => debug_assert(update.version == "8.0.0", "select the authentic release"),
    Err(error) => panic(error),
    _ => panic("the authentic update did not produce a candidate"),
  }
  match check_desktop_update(world, (0L, 0L, 0L), origin + "/bad") {
    Err(error) => debug_assert(error == "Droppass release signature did not verify", error),
    _ => panic("accepted altered release metadata"),
  }
}
''')
thread = threading.Thread(target=server.serve_forever, daemon=True)
thread.start()
try:
    result = run(pion, "test", "apps/vault", "--filter", "Desktop updater checks signed manifest bytes",
                 check=False, process_env=dict(env, DROPPASS_FIXTURE_ORIGIN=f"http://127.0.0.1:{server.server_port}"))
    print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    raise SystemExit(result.returncode)
finally:
    server.shutdown()
    server.server_close()
