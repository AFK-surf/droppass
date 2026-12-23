import re
from pathlib import Path


def externalize_bootstrap(output: Path, setup: str) -> None:
    index = output / "index.html"
    html = index.read_text()
    # The pinned Invar template starts Wasm compilation in a classic script.
    # Keep its initialization before the module consumes window._wp, without
    # requiring inline scripts or adding another route to the web server.
    preload = re.findall(r"<script>(.*?)</script>", html, flags=re.DOTALL)
    if len(preload) != 1 or "window._wp=" not in preload[0]:
        raise ValueError("Expected one Invar Wasm preloader")
    html = html.replace("<script>" + preload[0] + "</script>", "", 1)
    pattern = r'<script\s+type="module"\s*>(.*?)</script>'
    modules = re.findall(pattern, html, flags=re.DOTALL)
    if len(modules) != 1:
        raise ValueError("Invar HTML must contain one inline module bootstrap")
    html = re.sub(pattern, '<script type="module" src="./boot.mjs"></script>', html, flags=re.DOTALL)
    for attrs in re.findall(r"<script\b([^>]*)>", html, flags=re.IGNORECASE):
        if not re.search(r"\bsrc\s*=", attrs, flags=re.IGNORECASE):
            raise ValueError("The web bundle contains an inline script")
    (output / "boot.mjs").write_text(preload[0] + "\n" + setup + modules[0].strip() + "\n")
    index.write_text(html)
