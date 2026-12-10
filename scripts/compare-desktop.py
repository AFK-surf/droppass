#!/usr/bin/env python3
"""Compare legacy and Invar desktop references at their recorded viewport."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


STATES = {
    "create-vault": "01-create-vault",
    "locked-vault": "03-locked-vault",
    "empty-vault": "02-empty-vault",
    "items": ("09-list-detail", "09-list"),
    "item-detail": "09-list-detail",
    "item-edit": "10-edit-detail",
    "agents": "11-agents",
    "agents-populated": "27-agents-populated",
    "settings": "12-settings",
    "vault-manager": "13-vault-manager",
    "setup-agent": "22-setup-agent",
    "authorization": "17a-authorization-local",
    "authorization-choice": "17-authorization",
    "authorization-details": "26-authorization-details",
    "service-picker": "04-add-service-picker",
    "service-method": "05-add-service-method",
    "add-account": "06-add-account-editor",
    "add-custom": "07-add-custom-editor",
    "field-menu": "08-add-field-menu",
    "trash-detail": "21-trash-detail",
    "danger-zone": "23-danger-zone",
    "create-form": "24-create-vault-form",
    "connect-form": "25-connect-vault-form",
    "favorites": ("18-favorites", "19-favorites"),
    "tags": ("19-tag-filter", "20-tag-filter"),
    "trash": ("20-trash", "21-trash"),
    "collections": (None, "18-collections"),
    # The browser owns the old confirmation dialog. Compare its underlying page.
    "delete-confirmation": "21-trash-detail",
}


def fingerprint(paths):
    digest = sha256()
    for path in paths:
        digest.update(sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def compare(task):
    invar, old, new, output = task
    marker = output.with_suffix(".sha256")
    contents = fingerprint((invar, old, new))
    if output.exists() and marker.exists() and marker.read_text() == contents:
        return output.name

    subprocess.run(
        [sys.executable, str(invar), "diff", "--sbs", str(output), str(old), str(new)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    marker.write_text(contents)
    return output.name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("invar", type=Path)
    parser.add_argument("legacy_wide", type=Path)
    parser.add_argument("legacy_compact", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--state", action="append", choices=STATES, help="Compare only the named state. Repeat to select several.")
    args = parser.parse_args()
    states = args.state if args.state else list(STATES)

    args.output.mkdir(parents=True, exist_ok=True)
    tasks = []
    for theme in ("light", "dark"):
        for compact, legacy in enumerate((args.legacy_wide, args.legacy_compact)):
            prefix = f"{theme}-compact-" if compact else f"{theme}-"
            for name in states:
                reference = STATES[name]
                if isinstance(reference, tuple):
                    reference = reference[compact]
                if reference is None:
                    continue
                old = legacy / theme / f"{reference}.png"
                new = args.native / f"{prefix}{name}.png"
                missing = [path for path in (old, new) if not path.is_file()]
                if missing:
                    parser.error("missing reference image(s): " + ", ".join(map(str, missing)))
                tasks.append((args.invar, old, new, args.output / new.name))

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for name in workers.map(compare, tasks):
            print(name, flush=True)


if __name__ == "__main__":
    main()
