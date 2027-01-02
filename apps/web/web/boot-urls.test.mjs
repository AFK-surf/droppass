import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const repoRoot = fileURLToPath(new URL("../../..", import.meta.url));
const webDir = fileURLToPath(new URL(".", import.meta.url));

test("W6-Fix8 (M02): externalized boot.mjs resolves WASM and font from import.meta.url under /auth/callback and localizes boot copy", async () => {
  const dir = await mkdtemp(join(tmpdir(), "dp-boot-url-test-"));
  try {
    const fixtureHtml = [
      '<!doctype html>',
      '<html lang="en"><head><meta charset="utf-8">',
      '<link rel="preload" href="./inter.woff2" as="font" type="font/woff2" crossorigin>',
      '<script>{let q=new URLSearchParams(location.search),d=q.get("dark"),w=q.get("wasm"),u=w&&/^\\.\\/(?!.*\\.\\.)[A-Za-z0-9._-]+\\.wasm$/.test(w)?w:"./droppass_web.wasm",W=WebAssembly,n=()=>performance.now(),t=n(),o={u,b:0},e=()=>{};(o.r=fetch(u).then(x=>{if(!x.ok)throw Error("HTTP "+x.status);return x})).catch(e);window._wp=o}</script>',
      '</head><body>',
      '<div class="bt-tr" role="progressbar" aria-label="Loading" aria-valuetext="Loading runtime…"><div id="boot-p" class="ind"></div></div>',
      '<div id="boot-s">Loading runtime…</div><button id="boot-r" type="button">Reload</button>',
      '<noscript>Droppass requires JavaScript and WebGL2.</noscript>',
      '<script type="module">',
      'import{createPionRuntime as R}from"./pion_wasm_rt_web.min.mjs";',
      'let C=Object.assign({loading:"Loading runtime…",starting:"Starting app…",errorTitle:"Failed to load",stoppedTitle:"This page stopped after an error."},{"loading":"Loading runtime…","starting":"Starting app…","errorTitle":"Failed to load","stoppedTitle":"This page stopped after an error."},window.__invarBootConfig||{});',
      'let o=window._wp,u=o?.u||"./droppass_web.wasm";',
      'window.__mbhost?.faceAddAsync?.(1,"./inter.woff2",0);',
      'if(!window.__mbhost)throw Error("Failed to initialize host.js");',
      'export { C, u };',
      '</script></body></html>',
    ].join("\n");
    await writeFile(join(dir, "index.html"), fixtureHtml, "utf8");

    const py = `
import ast, pathlib, sys
sys.path.insert(0, str(pathlib.Path(${JSON.stringify(repoRoot)}) / "scripts"))
from invar_boot import externalize_bootstrap
tree = ast.parse((pathlib.Path(${JSON.stringify(repoRoot)}) / "scripts" / "build-web.py").read_text())
boot_text = None
for node in ast.walk(tree):
    if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "externalize_bootstrap":
        for kw in node.keywords:
            if kw.arg == "boot_text":
                boot_text = ast.literal_eval(kw.value)
assert boot_text, "build-web.py must pass boot_text to externalize_bootstrap"
externalize_bootstrap(pathlib.Path(${JSON.stringify(dir)}), 'import "./browser-host.mjs";\\n', boot_text=boot_text)
`;
    execFileSync("python3", ["-c", py], { cwd: repoRoot });

    const html = await readFile(join(dir, "index.html"), "utf8");
    const boot = await readFile(join(dir, "boot.mjs"), "utf8");

    assert.match(html, /<html lang="zh-CN">/);
    assert.match(html, /正在加载运行环境…/);
    assert.match(html, /重新加载/);
    assert.doesNotMatch(html, /Loading runtime…|>Reload</);
    assert.doesNotMatch(html, /<script>(?!.*src=)/i);

    assert.match(boot, /loading:\s*"正在加载运行环境…"/);
    assert.match(boot, /starting:\s*"正在启动 DropPass…"/);
    assert.match(boot, /errorTitle:\s*"加载失败"/);
    assert.match(boot, /stoppedTitle:\s*"页面遇到错误已停止运行。"/);
    assert.match(boot, /"loading":\s*"正在加载运行环境…"/);
    assert.match(boot, /"starting":\s*"正在启动 DropPass…"/);
    assert.match(boot, /"errorTitle":\s*"加载失败"/);
    assert.match(boot, /"stoppedTitle":\s*"页面遇到错误已停止运行。"/);
    assert.match(boot, /初始化运行环境失败，请重新加载。/);
    assert.doesNotMatch(boot, /Loading runtime…|Starting app…|Failed to load|This page stopped after an error\.|Failed to initialize host\.js/);

    const fetched = [];
    const fonts = [];
    const baseMetaUrl = "https://vault.example/boot.mjs";
    const evaluatePreload = (search) => {
      fetched.length = 0;
      const preloadLine = boot.split("\n")[0];
      const adapted = preloadLine.replaceAll("import.meta.url", JSON.stringify(baseMetaUrl));
      const win = {};
      const fn = new Function("location", "window", "fetch", "WebAssembly", "performance", adapted);
      fn(
        { search, href: `https://vault.example/auth/callback${search}` },
        win,
        async (url) => {
          fetched.push(String(url));
          return { ok: true, status: 200, headers: new Map() };
        },
        {},
        { now: () => 0 },
      );
      return { wp: win._wp, fetched: [...fetched] };
    };

    const defaultRun = evaluatePreload("?code=x&state=y");
    assert.equal(defaultRun.wp.u, "https://vault.example/droppass_web.wasm");
    assert.deepEqual(defaultRun.fetched, ["https://vault.example/droppass_web.wasm"]);

    const customWasmRun = evaluatePreload("?code=x&state=y&wasm=./alt.wasm");
    assert.equal(customWasmRun.wp.u, "https://vault.example/alt.wasm");
    assert.deepEqual(customWasmRun.fetched, ["https://vault.example/alt.wasm"]);

    const fallbackMatch = boot.match(/let o=window\._wp,u=o\?\.u\|\|([^;]+);/);
    assert.ok(fallbackMatch, "fallback wasm expression must exist");
    const fallbackUrl = new Function(fallbackMatch[1].replaceAll("import.meta.url", JSON.stringify(baseMetaUrl)) + "; return (" + fallbackMatch[1].replaceAll("import.meta.url", JSON.stringify(baseMetaUrl)) + ");")();
    assert.equal(fallbackUrl, "https://vault.example/droppass_web.wasm");

    const fontLine = boot.split("\n").find(l => l.includes("faceAddAsync"));
    assert.ok(fontLine, "font preload line must exist");
    new Function("window", fontLine.replaceAll("import.meta.url", JSON.stringify(baseMetaUrl)))({
      __mbhost: { faceAddAsync: (_id, url) => fonts.push(String(url)) },
    });
    assert.deepEqual(fonts, ["https://vault.example/inter.woff2"]);

    // Verify browser-host.mjs and vault-worker.mjs resolve worker/wasm via import.meta.url.
    const browserHost = await readFile(join(webDir, "browser-host.mjs"), "utf8");
    const vaultWorker = await readFile(join(webDir, "vault-worker.mjs"), "utf8");
    assert.match(browserHost, /new SharedWorker\(new URL\("\.\/vault-worker\.mjs", import\.meta\.url\)/);
    assert.match(vaultWorker, /fetch\(new URL\("\.\/droppass_web_crypto\.wasm", import\.meta\.url\)\)/);
    assert.doesNotMatch(browserHost, /new SharedWorker\(["']\.?\//);
    assert.doesNotMatch(vaultWorker, /fetch\(["']\.?\//);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});
