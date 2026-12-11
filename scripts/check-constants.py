#!/usr/bin/env python3
"""Check literal limits, retry and timeout settings, and revision pins.

Register each finding in the Constants register with its path, exact source
policy setting, and rationale. Settings are independent of line numbers.
"""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = {".c", ".h", ".m", ".erl", ".escript", ".gleam", ".pion", ".py", ".mjs",
          ".js", ".sh", ".toml", ".yml", ".yaml"}
NUMBER = r"(?P<value>[0-9][0-9_]*(?:\.[0-9]+)?[LU]*(?:\s*[*+]\s*(?:[0-9_]+|\?\w+))*)\b"
POLICY = r"(?:timeout|deadline|budget|retry|retries|backoff|heartbeat|limit|debounce|connect_ms|reconnect_ms|approval_seconds|read_chunk_bytes|random_bytes)"
NAME = rf"(?P<name>[\w-]*{POLICY}[\w-]*)"
RULES = [
    # A numeric policy setting, including typed declarations and Erlang macros.
    re.compile(rf"(?ix)(?<![\w-]){NAME}\b\s*(?::\s*[A-Za-z_]\w*\s*|\(\)\s*->\s*\w+\s*\{{\s*)?"
               rf"(?:=>|:=|[=:, ]|(?<=\{{))\s*{NUMBER}"),
    re.compile(rf"(?i)\b(?P<name>deadline)\s*=\s*(?:time\.monotonic|clock_monotonic_us)\(\)\s*\+\s*{NUMBER}"),
    re.compile(rf"\b(?P<name>send_after|start_timer|sleep_ms)\([^,\n]+,\s*{NUMBER}"),
    re.compile(rf"(?P<name>--retry|--connect-timeout|--max-time|--speed-limit|--speed-time)\s+{NUMBER}"),
    re.compile(r"(?P<name>elapsed)\" -gt (?P<value>\d+)"),
    re.compile(r"\b(?P<name>rev)\s*=\s*['\"](?P<value>[^'\"]+)"),
    re.compile(r"(?P<name>[A-Z_]+_REV|otp-version|gleam-version|rebar3-version):\s*['\"]?(?P<value>[\w.]+)"),
    re.compile(r"uses:\s*(?P<name>[\w./-]+)@(?P<value>[\w./-]+)"),
    re.compile(r"\b(?P<name>read_body_bits|read_body_to_bitstring|require_bit_array_body|"
               r"require_string_body|max_body_bytes|max_body_size)\b"
               r"(?:\s*=\s*(?P<value>[\w]+))?"),
]

ENTRY = re.compile(r"^\| `([^`]+)` \| `([^`]+)` \| [^|]+ \|$", re.MULTILINE)


def tracked_sources():
    output = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT
    )
    for name in sorted(set(output.decode().split("\0"))):
        path = ROOT / name
        if path.suffix in SOURCE and path.is_file() and path != Path(__file__).resolve():
            yield name, path


def candidates():
    for name, path in tracked_sources():
        for number, source in enumerate(path.read_text().splitlines(), 1):
            line = source.strip()
            if not line or line.startswith(("//", "# ", "%%", "*")):
                continue
            for rule in RULES:
                for match in rule.finditer(line):
                    key = match["name"]
                    if match["value"] is not None:
                        key += " " + match["value"]
                    yield name, number, key


def main():
    register = (ROOT / "CONSTANTS.md").read_text()
    registered = set(ENTRY.findall(register))
    missing = {}
    for name, number, key in candidates():
        if (name, key) not in registered:
            missing.setdefault((name, key), number)
    for (name, key), number in missing.items():
        print(f"{name}:{number}: missing constants registration: {key}")
    print(f"{len(missing)} unregistered constants")
    return int(bool(missing))


if __name__ == "__main__":
    raise SystemExit(main())
