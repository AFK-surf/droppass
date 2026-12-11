"""Run an isolated real MinIO, Redis and Droppass for browser acceptance."""
from contextlib import ExitStack
import os
from pathlib import Path
import secrets
import signal
import sys
import tempfile
import time

work = Path.cwd()
src = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(src / "server/test"))
from s3_sync import Minio, free_port, running, wait_for_endpoint

web_port = int(sys.argv[2])
access = secrets.token_hex(12)
secret = secrets.token_hex(24)
bucket = "droppass-browser-acceptance"
redis_url = sys.argv[3]


def stop(*_args):
    raise SystemExit(0)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGINT, stop)
with tempfile.TemporaryDirectory(prefix="droppass-pr7-minio-") as path, ExitStack() as stack:
    fixture = Path(path)
    s3_port = free_port()
    s3_log = fixture / "minio.log"
    s3 = stack.enter_context(running(
        [str(src / "droppass-minio"), "server", "--address", f"127.0.0.1:{s3_port}",
         "--console-address", "127.0.0.1:0", str(fixture / "objects")],
        dict(os.environ, MINIO_ROOT_USER=access, MINIO_ROOT_PASSWORD=secret,
             MINIO_BROWSER="off", MINIO_UPDATE="off"),
        s3_log,
    ))
    wait_for_endpoint(s3_port, "/minio/health/ready", s3, s3_log)
    Minio(f"127.0.0.1:{s3_port}", access, secret, secure=False).make_bucket(bucket)
    env = dict(os.environ, DROPPASS_STORAGE=f"s3://{bucket}", DROPPASS_PORT=str(web_port),
        DROPPASS_BIND="127.0.0.1", DROPPASS_S3_ENDPOINT=f"http://127.0.0.1:{s3_port}",
        DROPPASS_S3_REGION="us-east-1", DROPPASS_S3_ACCESS_KEY_ID=access,
        DROPPASS_S3_SECRET_ACCESS_KEY=secret, DROPPASS_REDIS_URL=redis_url,
        DROPPASS_WEB_ROOT=str(src / "droppass-server-linux-x64/web"))
    server_log = fixture / "droppass.log"
    service = stack.enter_context(running([str(src / "droppass-server-linux-x64/start.sh")], env, server_log))
    wait_for_endpoint(web_port, "/healthz", service, server_log)
    print(f"Real MinIO and Redis browser fixture ready on {web_port}", flush=True)
    while service.poll() is None:
        time.sleep(1)
    raise RuntimeError(server_log.read_text(errors="replace")[-4000:])
