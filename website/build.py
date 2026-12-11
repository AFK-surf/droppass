"""Build the Invar landing page with same-origin scripts and brand assets."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--invar", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    out = args.out.resolve()
    subprocess.run(
        [sys.executable, args.invar.resolve(), "web", "build", "--pkg", "website",
         "--out", out, "--title", "Droppass — secrets for agents", "--json"], cwd=source.parent, check=True
    )
    for asset in (source / "assets").iterdir():
        shutil.copyfile(asset, out / asset.name)
    base = subprocess.check_output(
        [sys.executable, source.parent / "scripts/release/distribution.py", "installer-base"], text=True
    ).strip()
    macos = os.environ.get("DROPPASS_RELEASE_MACOS") != "false"
    (out / "distribution.mjs").write_text(
        f"export const installBase = {json.dumps(base)};\nexport const macosAvailable = {json.dumps(macos)};\n"
    )
    document = out / "index.html"
    pattern = re.compile(r'<script type="module">(.*?)</script>', re.DOTALL)
    html = document.read_text()
    modules = pattern.findall(html)
    if len(modules) != 1:
        raise ValueError("Expected one generated Invar module")
    fonts = (
        'for (const [face, path] of [[6, "./noto-mono.ttf"], [7, "./noto-mono-bold.ttf"]]) {\n'
        '  const font = await fetch(path);\n'
        '  if (!font.ok) throw new Error("Could not load the terminal font");\n'
        '  await window.__mbhost.faceAddAsync(face, await font.arrayBuffer(), 0);\n'
        '}\n'
    )
    (out / "boot.mjs").write_text('import "./platform.mjs";\n' + fonts + modules[0])
    html = pattern.sub('<script type="module" src="./boot.mjs"></script>', html)
    html = html.replace('href="data:,"', 'href="./favicon.svg"', 1)
    description = (
        "Local-first keychain with optional encrypted sync and human-in-the-loop "
        "approval for AI agents."
    )
    html = re.sub(r'<meta name="description" content="[^"]*">', f'<meta name="description" content="{description}">', html, count=1)
    document.write_text(html)


if __name__ == "__main__":
    main()
