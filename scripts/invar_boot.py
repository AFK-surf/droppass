from __future__ import annotations

import json
import re
from pathlib import Path


def resolve_relative_asset_urls(code: str) -> str:
    """Resolve runtime ./asset URLs against import.meta.url for nested routes like /auth/callback."""
    code = re.sub(
        r'(\bw&&/(?:\\/|[^/])+/\.test\(w\)\?w:"\./[^"]+\.wasm")',
        r"new URL(\1,import.meta.url).href",
        code,
    )
    code = re.sub(
        r'(\bo\?\.u\|\|)("\./[^"]+\.wasm")',
        r"\1new URL(\2,import.meta.url).href",
        code,
    )
    code = re.sub(
        r'(faceAddAsync(?:\?\.)?\([^,]+,\s*)("\./[^"]+")',
        r"\1new URL(\2,import.meta.url).href",
        code,
    )
    code = re.sub(
        r'\bfetch\(("\./[^"]+")\)',
        r"fetch(new URL(\1,import.meta.url).href)",
        code,
    )
    return code


def apply_boot_text(html: str, module_js: str, boot_text: dict[str, str]) -> tuple[str, str]:
    lang = boot_text.get("lang")
    if lang:
        html = re.sub(r'<html\s+lang="[^"]*"', f'<html lang="{lang}"', html, count=1)
    aria_label = boot_text.get("ariaLabel")
    if aria_label:
        html = html.replace('aria-label="Loading"', f'aria-label="{aria_label}"')
    def replace_boot_key(js: str, key: str, english: str, localized: str) -> str:
        val_en = json.dumps(english, ensure_ascii=False)
        val_zh = json.dumps(localized, ensure_ascii=False)
        js = js.replace(f"{key}:{val_en}", f"{key}:{val_zh}")
        js = js.replace(f"{json.dumps(key)}:{val_en}", f"{json.dumps(key)}:{val_zh}")
        return js

    loading = boot_text.get("loading")
    if loading:
        html = html.replace('aria-valuetext="Loading runtime…"', f'aria-valuetext="{loading}"')
        html = html.replace('<div id="boot-s">Loading runtime…</div>', f'<div id="boot-s">{loading}</div>')
        module_js = replace_boot_key(module_js, "loading", "Loading runtime…", loading)
    starting = boot_text.get("starting")
    if starting:
        module_js = replace_boot_key(module_js, "starting", "Starting app…", starting)
    error_title = boot_text.get("errorTitle")
    if error_title:
        module_js = replace_boot_key(module_js, "errorTitle", "Failed to load", error_title)
    stopped_title = boot_text.get("stoppedTitle")
    if stopped_title:
        module_js = replace_boot_key(module_js, "stoppedTitle", "This page stopped after an error.", stopped_title)
    retry_text = boot_text.get("retryText")
    if retry_text:
        html = html.replace('<button id="boot-r" type="button">Reload</button>', f'<button id="boot-r" type="button">{retry_text}</button>')
    noscript_text = boot_text.get("noscriptText")
    if noscript_text:
        html = re.sub(r"<noscript>.*?</noscript>", f"<noscript>{noscript_text}</noscript>", html, count=1, flags=re.DOTALL)
    init_host_error = boot_text.get("initHostError")
    if init_host_error:
        module_js = module_js.replace('"Failed to initialize host.js"', json.dumps(init_host_error, ensure_ascii=False))
    return html, module_js


def externalize_bootstrap(output: Path, setup: str, boot_text: dict[str, str] | None = None) -> None:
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
    preload_js = resolve_relative_asset_urls(preload[0])
    module_js = resolve_relative_asset_urls(modules[0].strip())
    if boot_text:
        html, module_js = apply_boot_text(html, module_js, boot_text)
    (output / "boot.mjs").write_text(preload_js + "\n" + setup + module_js + "\n")
    index.write_text(html)
