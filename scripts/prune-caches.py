#!/usr/bin/env python3
"""Delete superseded Pion GitHub Actions caches saved by main.

Main pushes save hash-keyed caches (see .github/workflows/ci.yml) and GitHub
only evicts at the 10 GiB repository cap. This keeps the newest few active
entries for the pinned PION_REV and prunes expired revisions and excess old
entries. Unknown prefixes and non-main refs are never touched.

Dry-run is the default; pass --apply to delete caches.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Callable

MAIN_REF = "refs/heads/main"
CAS_KEEP = 2
STDLIB_KEEP = 2
GIT_KEEP = 2

PION_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
CI_PION_REV_RE = re.compile(r"^\s*PION_REV:\s*([0-9a-f]{40})\s*$", re.MULTILINE)
PION_SCOPED_KEY_RE = re.compile(
    r"^(pion-(?:cas|stdlib))-([A-Za-z0-9_]+-[A-Za-z0-9_]+)-([0-9a-f]{40})-(.+)$"
)
PION_GIT_KEY_RE = re.compile(
    r"^pion-git-([A-Za-z0-9_]+-[A-Za-z0-9_]+)-([0-9a-f]{64})$"
)


class GhError(RuntimeError):
    pass


def read_pion_rev(workflow_path: Path) -> str:
    text = workflow_path.read_text(encoding="utf-8")
    matches = CI_PION_REV_RE.findall(text)
    if len(matches) != 1:
        raise ValueError(f"expected exactly one PION_REV in {workflow_path}, found {len(matches)}")
    return matches[0]


def _newest_first(caches: list[dict]) -> list[dict]:
    return sorted(
        caches,
        key=lambda c: (
            str(c.get("last_accessed_at") or c.get("created_at", "")),
            str(c.get("created_at", "")),
            int(c["id"]),
        ),
        reverse=True,
    )


def select_stale_ids(caches: list[dict], pion_sha: str) -> list[int]:
    """Return sorted, de-duplicated cache IDs on main that should be deleted."""
    if not PION_SHA_RE.fullmatch(pion_sha):
        raise ValueError(f"invalid 40-hex PION_REV: {pion_sha!r}")

    stale: set[int] = set()
    scoped_groups: dict[tuple[str, str], list[dict]] = {}
    git_groups: dict[str, list[dict]] = {}

    for cache in caches:
        if cache.get("ref") != MAIN_REF:
            continue
        key = str(cache.get("key", ""))
        scoped_match = PION_SCOPED_KEY_RE.fullmatch(key)
        if scoped_match:
            kind, target, sha, _ = scoped_match.groups()
            if sha != pion_sha:
                stale.add(int(cache["id"]))
            else:
                scoped_groups.setdefault((kind, target), []).append(cache)
            continue
        git_match = PION_GIT_KEY_RE.fullmatch(key)
        if git_match:
            git_groups.setdefault(git_match.group(1), []).append(cache)

    keep_by_kind = {"pion-cas": CAS_KEEP, "pion-stdlib": STDLIB_KEEP}
    for (kind, _target), group in scoped_groups.items():
        keep_limit = keep_by_kind[kind]
        for cache in _newest_first(group)[keep_limit:]:
            stale.add(int(cache["id"]))

    for group in git_groups.values():
        for cache in _newest_first(group)[GIT_KEEP:]:
            stale.add(int(cache["id"]))

    return sorted(stale)


def _default_run_gh(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(["gh", *args], capture_output=True, text=True)


def _parse_pages(text: str) -> list[dict]:
    """Parse `gh api --paginate` output: one JSON document per page, concatenated."""
    decoder = json.JSONDecoder()
    caches: list[dict] = []
    pos = 0
    while True:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        if pos >= len(text):
            return caches
        page, pos = decoder.raw_decode(text, pos)
        pages = page if isinstance(page, list) else [page]
        for item in pages:
            caches.extend(item.get("actions_caches", []))


def list_caches(repo: str, run_gh: Callable = _default_run_gh) -> list[dict]:
    res = run_gh(["api", "--paginate", f"repos/{repo}/actions/caches?per_page=100&ref={MAIN_REF}"])
    if res.returncode != 0:
        raise GhError(f"listing caches failed: {res.stderr.strip()}")
    return [c for c in _parse_pages(res.stdout) if c.get("ref") == MAIN_REF]


def prune_caches(
    repo: str,
    pion_sha: str,
    *,
    apply: bool = False,
    run_gh: Callable = _default_run_gh,
) -> dict:
    caches = list_caches(repo, run_gh)
    by_id = {int(c["id"]): c for c in caches}
    stale = select_stale_ids(caches, pion_sha)
    deleted = skipped = freed = 0
    for cid in stale:
        size = int(by_id[cid].get("size_in_bytes", 0))
        if not apply:
            print(f"would delete {cid} {by_id[cid].get('key')} ({size} B)")
            freed += size
            continue
        res = run_gh(["api", "-X", "DELETE", f"repos/{repo}/actions/caches/{cid}"])
        if res.returncode != 0:
            if "HTTP 404" in (res.stderr or "") + (res.stdout or ""):
                skipped += 1
                continue
            raise GhError(f"deleting cache {cid} failed: {res.stderr.strip()}")
        deleted += 1
        freed += size
    total = sum(int(c.get("size_in_bytes", 0)) for c in caches)
    summary = {
        "total": len(caches),
        "total_bytes": total,
        "stale": len(stale),
        "deleted": deleted,
        "skipped_404": skipped,
        "freed_bytes": freed,
        "kept": len(caches) - len(stale),
        "apply": apply,
    }
    verb = "freed" if apply else "would free"
    print(
        f"caches on {MAIN_REF}: {len(caches)} ({total / 2**20:.1f} MiB); "
        f"stale {len(stale)}, deleted {deleted}, 404-skipped {skipped}, "
        f"{verb} {freed} B ({freed / 2**20:.1f} MiB), kept {summary['kept']}"
    )
    return summary


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""))
    ap.add_argument(
        "--workflow",
        default=".github/workflows/ci.yml",
        help="workflow file containing PION_REV (default: .github/workflows/ci.yml)",
    )
    ap.add_argument(
        "--apply",
        action="store_true",
        help="actually delete stale caches (default is dry-run)",
    )
    args = ap.parse_args(argv)
    if not args.repo:
        ap.error("--repo or GITHUB_REPOSITORY is required")
    try:
        pion_sha = read_pion_rev(Path(args.workflow))
        prune_caches(args.repo, pion_sha, apply=args.apply)
    except (GhError, ValueError, OSError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
