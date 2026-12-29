"""Prepare the Windows SDK for desktop validation or packaging."""
import os
from pathlib import Path
import shutil
import subprocess

program_files = Path(os.environ["ProgramFiles"])
vswhere = Path(os.environ["ProgramFiles(x86)"]) / "Microsoft Visual Studio/Installer/vswhere.exe"
installation = subprocess.check_output(
    [vswhere, "-latest", "-version", "[17.0,18.0)", "-requires", "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
     "-property", "installationPath"], text=True,
).strip()
if not installation:
    raise SystemExit("Missing the Visual Studio x64 build tools")

vcvars = Path(installation) / "VC/Auxiliary/Build/vcvars64.bat"
native = subprocess.check_output(
    f'cmd.exe /d /s /c ""{vcvars}" >nul && set"', text=True,
)
env = dict(os.environ)
env.update(line.split("=", 1) for line in native.splitlines() if "=" in line and not line.startswith("="))
llvm = program_files / "LLVM/bin"
env.update(CC=str(llvm / "clang.exe"), CXX=str(llvm / "clang++.exe"), PION_WIN_ABI="msvc")
env.pop("PION_RT_LIB", None)
# Supply only the SQLite header and import library to the MSVC build.
ucrt = Path(os.environ["DROPPASS_UCRT_PREFIX"])
sqlite = Path(os.environ["DROPPASS_WINDOWS_FIXTURE"]) / "sqlite"
sqlite.mkdir(exist_ok=True)
shutil.copyfile(ucrt / "include/sqlite3.h", sqlite / "sqlite3.h")
shutil.copyfile(ucrt / "lib/libsqlite3.dll.a", sqlite / "sqlite3.lib")
env["LIB"] = str(sqlite) + os.pathsep + env.get("LIB", "")
env["CPATH"] = os.pathsep.join((str(sqlite), str(Path(env["PION_SRC"]) / "runtime")))
env["PATH"] = os.pathsep.join((str(ucrt / "bin"), env.get("PATH", "")))

pionc = Path(os.environ["PIONC"])

# Resolve the exact Invar dependency before staging the SDK checked by its
# manifest. Fetching through the dependency checkout keeps the pin authoritative.
subprocess.run([pionc, "check", "apps/vault/desktop"], env=env, check=True)
cache = Path(env["PION_CACHE_DIR"])
git_cache = cache / "git"
fetch = next(
    (p for p in sorted(git_cache.rglob("packages/host/tools/fetch-webview2.sh")) if p.is_file()),
    None,
) if git_cache.is_dir() else None
if fetch is None:
    raise SystemExit(f"WebView2 setup script missing from resolved dependency cache {cache}")
bash = subprocess.check_output(["where.exe", "bash.exe"], text=True).splitlines()[0]
subprocess.run([bash, fetch], cwd=fetch.parent, env=env, check=True)
if env.get("DROPPASS_WINDOWS_OUTPUT"):
    env["DROPPASS_WINDOWS_RUNTIME_DIR"] = str(ucrt / "bin")
    subprocess.run(
        [bash, "scripts/release/package-desktop.sh", env["DROPPASS_WINDOWS_HELPER_DIR"],
         env["DROPPASS_WINDOWS_OUTPUT"]], env=env, check=True,
    )
else:
    subprocess.run(
        [pionc, "test", "apps/vault", "--filter", "native CLI to Invar approval and SQLite vault"],
        env=env, check=True,
    )
