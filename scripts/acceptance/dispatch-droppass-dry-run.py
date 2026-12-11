"""Dispatch a non-publishing build with a one-use public key for compiled clients."""
import base64
import secrets
import subprocess
import sys

ref = sys.argv[1]
pkcs8 = bytes.fromhex("3034020100300b060960864801650304031304228020")
spki_prefix = bytes.fromhex("30820a32300b060960864801650304031303820a2100")
spki = subprocess.run(
    ["openssl", "pkey", "-inform", "DER", "-pubout", "-outform", "DER"],
    input=pkcs8 + secrets.token_bytes(32), capture_output=True, check=True,
).stdout
if not spki.startswith(spki_prefix) or len(spki) != len(spki_prefix) + 2592:
    raise SystemExit("Unexpected temporary ML-DSA-87 public key encoding")
public_key = base64.b64encode(spki[len(spki_prefix):]).decode()
subprocess.run(
    ["gh", "workflow", "run", "release.yml", "-R", "AFK-surf/droppass", "--ref", ref,
     "-f", "distribution_dry_run=true", "-f", f"release_public_key={public_key}"],
    check=True,
)
