"""Exercise installed Windows release executables using external UI input."""
import csv
import ctypes
from ctypes import wintypes
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile

from PIL import ImageChops, ImageFilter, ImageGrab, ImageOps

user32 = ctypes.windll.user32
user32.SetProcessDPIAware()
window_callback = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
user32.GetForegroundWindow.restype = wintypes.HWND
user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
user32.SetForegroundWindow.argtypes = [wintypes.HWND]
user32.IsWindowVisible.argtypes = [wintypes.HWND]
user32.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
user32.ClientToScreen.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.POINT)]
user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
user32.VkKeyScanW.argtypes = [wintypes.WCHAR]
user32.VkKeyScanW.restype = ctypes.c_short


def install(assets, name, destination):
    archive = assets / name
    checksum, recorded_name = (assets / (name + ".sha256")).read_text().split()
    if recorded_name.removeprefix("*") != name:
        raise ValueError(f"Checksum file names {recorded_name}, expected {name}")
    with archive.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != checksum:
            raise ValueError(f"SHA-256 mismatch for {name}")
    print(f"{name}: SHA-256 OK", flush=True)
    with ZipFile(archive) as zipped:
        zipped.extractall(destination)


def windows(pid, title=None):
    handles = []

    @window_callback
    def record(handle, _):
        owner = wintypes.DWORD()
        user32.GetWindowThreadProcessId(handle, ctypes.byref(owner))
        if owner.value != pid or not user32.IsWindowVisible(handle):
            return True
        if title:
            text = ctypes.create_unicode_buffer(len(title) + 2)
            user32.GetWindowTextW(handle, text, len(text))
            if text.value != title:
                return True
        handles.append(handle)
        return True

    user32.EnumWindows(record, 0)
    foreground = user32.GetForegroundWindow()
    return sorted(handles, key=lambda handle: handle != foreground)


def capture(handle):
    rect = wintypes.RECT()
    origin = wintypes.POINT()
    if not user32.GetClientRect(handle, ctypes.byref(rect)) or not user32.ClientToScreen(handle, ctypes.byref(origin)):
        raise ctypes.WinError()
    bounds = origin.x, origin.y, origin.x + rect.right, origin.y + rect.bottom
    return ImageGrab.grab(bbox=bounds, all_screens=True), origin.x, origin.y


def recognize(image, tesseract):
    image = image.resize((image.width * 2, image.height * 2))
    png = io.BytesIO()
    image.save(png, format="PNG")
    result = subprocess.run(
        [tesseract, "stdin", "stdout", "-l", "chi_sim+eng", "--psm", "11", "tsv"],
        input=png.getvalue(), capture_output=True, check=True, timeout=8,
    )
    lines = {}
    for word in csv.DictReader(io.StringIO(result.stdout.decode("utf-8")), delimiter="\t"):
        if word["text"].strip():
            key = tuple(word[field] for field in ("block_num", "par_num", "line_num"))
            lines.setdefault(key, []).append(word)
    return lines.values()


def find_text(lines, label):
    # Preserve Unicode word characters (including CJK) so localized UI labels match.
    wanted = re.sub(r"[\W_]+", "", label.lower(), flags=re.UNICODE)
    for line in lines:
        words = [re.sub(r"[\W_]+", "", word["text"].lower(), flags=re.UNICODE) for word in line]
        for start in range(len(words)):
            joined = ""
            for end in range(start, len(words)):
                joined += words[end]
                if joined == wanted:
                    first, last = line[start], line[end]
                    return (int(first["left"]) + int(last["left"]) + int(last["width"])) // 4, (
                        2 * int(first["top"]) + int(first["height"])
                    ) // 4
                if not wanted.startswith(joined):
                    break
    return None


def primary_button(image, label, tesseract):
    # Inverting the full window leaves a dark border around the light button
    # label. Estimate the local background and isolate just the lighter ink.
    gray = image.convert("L")
    background = gray.filter(ImageFilter.MedianFilter(11))
    ink = ImageOps.invert(ImageChops.subtract(gray, background))
    return find_text(recognize(ink, tesseract), label)


def find_control(desktop, label, tesseract, evidence, click=True):
    deadline = time.monotonic() + 35
    while time.monotonic() < deadline:
        if desktop.poll() is not None:
            raise RuntimeError(f"Packaged desktop exited ({desktop.returncode})")
        for window in windows(desktop.pid):
            user32.SetForegroundWindow(window)
            time.sleep(0.2)
            image, left, top = capture(window)
            image.save(evidence)
            readable = ImageOps.autocontrast(image.convert("L"))
            lines = recognize(readable, tesseract)
            target = find_text(lines, label)
            if target is None:
                target = find_text(recognize(ImageOps.invert(readable), tesseract), label)
            if target is None:
                target = primary_button(image, label, tesseract)
            if target is not None:
                if user32.GetForegroundWindow() != window:
                    raise RuntimeError("Cannot focus the packaged Droppass window")
                if not click:
                    return
                click_at(left + target[0], top + target[1])
                return
        time.sleep(0.3)
    raise TimeoutError(f"Could not find {label!r} in a packaged Droppass window")


def click_at(x, y):
    user32.SetCursorPos(x, y)
    user32.mouse_event(2, 0, 0, 0, 0)
    user32.mouse_event(4, 0, 0, 0, 0)


def approve(desktop, pending, evidence, tesseract, previous=None):
    deadline = time.monotonic() + 35
    while time.monotonic() < deadline:
        if pending.poll() is not None:
            stdout, stderr = pending.communicate()
            raise RuntimeError(f"CLI exited before approval: {pending.returncode}; {stderr}; {stdout}")
        for window in windows(desktop.pid, "授权请求"):
            if window == previous:
                continue
            user32.SetForegroundWindow(window)
            time.sleep(0.2)
            if user32.GetForegroundWindow() != window:
                continue
            image, left, top = capture(window)
            image.save(evidence)
            button = primary_button(image, "允许", tesseract)
            if button is not None:
                click_at(left + button[0], top + button[1])
                return window
        time.sleep(0.3)
    raise TimeoutError("Packaged approval window did not present its Allow button")


def press_key(key):
    user32.keybd_event(key, 0, 0, 0)
    user32.keybd_event(key, 0, 2, 0)


def type_lowercase(value):
    for char in value:
        key = user32.VkKeyScanW(char)
        if not 0 <= key < 256:
            raise ValueError(f"Fixture character has no unmodified key: {char!r}")
        press_key(key)


def report_startup_failure(data_dir, evidence):
    # Report ownership and inheritance without recording the runner account.
    shell = r"""
$identity = [System.Security.Principal.WindowsIdentity]::GetCurrent().User
foreach ($path in @($env:DROPPASS_DATA_DIR, (Join-Path $env:DROPPASS_DATA_DIR 'vault.lock'))) {
    if (!(Test-Path -LiteralPath $path)) {
        Write-Output "$(Split-Path $path -Leaf): absent"
        continue
    }
    $acl = Get-Acl -LiteralPath $path
    $owner = $acl.GetOwner([System.Security.Principal.SecurityIdentifier])
    $rules = $acl.GetAccessRules($true, $true, [System.Security.Principal.SecurityIdentifier])
    $other = @($rules | Where-Object { $_.IdentityReference -ne $identity }).Count
    Write-Output "$(Split-Path $path -Leaf): owner is runner = $($owner -eq $identity); rules = $($rules.Count); other identity rules = $other"
}
"""
    diagnose = subprocess.run(
        ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", shell],
        env=dict(os.environ, DROPPASS_DATA_DIR=str(data_dir)), capture_output=True, text=True, timeout=8,
    )
    (evidence / "startup-diagnostics.log").write_text(diagnose.stdout + diagnose.stderr)
    print(diagnose.stdout, end="", flush=True)


def verify(assets, evidence, tesseract):
    with tempfile.TemporaryDirectory(prefix="droppass-win-") as temporary:
        fixture = Path(temporary)
        install(assets, "droppass-cli-windows-x64.zip", fixture)
        install(assets, "droppass-desktop-windows-x64.zip", fixture)
        desktop_binary = fixture / "droppass-desktop-windows-x64/droppass-vault.exe"
        cli = str(fixture / "droppass.exe")
        env = dict(os.environ, DROPPASS_DATA_DIR=str(fixture / "vault"))

        def command(*args):
            return subprocess.check_output([cli, *args], env=env, text=True, timeout=15)

        with (evidence / "desktop.log").open("w") as log:
            desktop = subprocess.Popen([desktop_binary], env=env, stdout=log, stderr=subprocess.STDOUT)
            pending = None
            try:
                def click(label, name, **options):
                    find_control(desktop, label, tesseract, evidence / name, **options)
                click("创建密钥库", "create.png", click=False)
                type_lowercase("synthetic master password")
                press_key(13)  # Enter submits the focused master-password field.
                click("暂无条目", "unlocked.png", click=False)
                command("connect", "local", "--agent-name", "Windows acceptance",
                        "--agent-description", "Packaged IPC verification")
                status = json.loads(command("status", "--json"))
                assert status["status"] == "Vault unlocked", status
                print(json.dumps(status), flush=True)
                pending = subprocess.Popen(
                    [cli, "add", "--app", "github", "--secret-name", "Synthetic fixture", "--json"],
                    env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                click("账号密码登录", "add.png")
                click("输入密码", "editor.png")
                type_lowercase("synthetic credential")
                click("保存", "save.png")
                output, error = pending.communicate(timeout=15)
                assert pending.returncode == 0 and json.loads(output)["secret_id"], error
                pending = subprocess.Popen(
                    [cli, "get", "Synthetic fixture", "--fields", "password", "--json"],
                    env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                item_window = approve(desktop, pending, evidence / "approval-item.png", tesseract)
                approve(desktop, pending, evidence / "approval-field.png", tesseract, previous=item_window)
                output, error = pending.communicate(timeout=15)
                assert pending.returncode == 0 and json.loads(output) == {"password": "synthetic credential"}, error
                print("Packaged CLI received the approved synthetic credential", flush=True)
            except RuntimeError:
                if desktop.poll() is not None:
                    report_startup_failure(fixture / "vault", evidence)
                raise
            finally:
                if pending is not None and pending.poll() is None:
                    pending.kill()
                    pending.communicate()
                if desktop.poll() is None:
                    desktop.terminate()
                desktop.wait(timeout=10)


if __name__ == "__main__":
    assets, evidence = (Path(value).resolve() for value in sys.argv[1:3])
    evidence.mkdir(parents=True, exist_ok=True)
    verify(assets, evidence, sys.argv[3])
