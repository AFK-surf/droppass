"""Build the Invar web bundle and put its bootstrap in a same-origin module."""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def externalize_bootstrap(output: Path) -> None:
    index = output / "index.html"
    html = index.read_text()
    pattern = r'<script\s+type="module"\s*>(.*?)</script>'
    modules = re.findall(pattern, html, flags=re.DOTALL)
    if len(modules) != 1:
        raise ValueError("Invar HTML must contain one inline module bootstrap")
    html = re.sub(pattern, '<script type="module" src="./boot.mjs"></script>', html, flags=re.DOTALL)
    for attrs in re.findall(r"<script\b([^>]*)>", html, flags=re.IGNORECASE):
        if not re.search(r"\bsrc\s*=", attrs, flags=re.IGNORECASE):
            raise ValueError("The web bundle contains an inline script")
    (output / "boot.mjs").write_text('import "./browser-host.mjs";\n' + modules[0].strip() + "\n")
    index.write_text(html)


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
        externalize_bootstrap(stage)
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
