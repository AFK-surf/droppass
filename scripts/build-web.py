"""Build the Invar web bundle and put its bootstrap in a same-origin module."""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from invar_boot import externalize_bootstrap


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--invar", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    # Invar preserves the upstream asset modes, which can be read-only in
    # Pion's dependency cache. Always build into a fresh staging directory.
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".droppass-web-") as staging:
        stage = Path(staging)
        subprocess.run(
            [sys.executable, str(args.invar.resolve()), "web", "build",
             "--pkg", "apps/web", "--out", str(stage), "--title", "Droppass", "--json"],
            cwd=root,
            check=True,
        )
        subprocess.run(
            [os.environ.get("PIONC", "pionc"), "build", "--release", "--target", "wasm32",
             "--wasm-plugin", "apps/web/crypto", "-o", str(stage / "droppass_web_crypto.wasm")],
            cwd=root,
            check=True,
        )
        externalize_bootstrap(
            stage,
            'import "./browser-host.mjs";\n',
            boot_text={
                "lang": "zh-CN",
                "ariaLabel": "正在加载",
                "loading": "正在加载运行环境…",
                "starting": "正在启动 DropPass…",
                "errorTitle": "加载失败",
                "stoppedTitle": "页面遇到错误已停止运行。",
                "retryText": "重新加载",
                "noscriptText": "DropPass 需要启用 JavaScript 和 WebGL2 才能运行。",
                "initHostError": "初始化运行环境失败，请重新加载。",
            },
        )
        for module in ("browser-host.mjs", "vault-worker.mjs", "encrypted-store.mjs", "vault-sync.mjs"):
            shutil.copyfile(root / "apps/web/web" / module, stage / module)
        for asset in sorted(stage.rglob("*")):
            name = asset.relative_to(stage)
            if not asset.is_file() or name == Path("index.html") or any(part.startswith(".") for part in name.parts):
                continue
            destination = output / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            asset.replace(destination)
        (stage / "index.html").replace(output / "index.html")



if __name__ == "__main__":
    main()
