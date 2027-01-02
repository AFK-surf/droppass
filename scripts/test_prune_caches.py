#!/usr/bin/env python3
"""Offline unit tests for scripts/prune-caches.py."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

_SPEC = importlib.util.spec_from_file_location(
    "prune_caches", Path(__file__).with_name("prune-caches.py")
)
pc = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(pc)

CUR = "a" * 40
OLD = "b" * 40
CI_WORKFLOW = Path(__file__).resolve().parent.parent / ".github" / "workflows" / "ci.yml"


def cache(
    cid: int,
    key: str,
    day: int,
    *,
    accessed_day: int | None = None,
    ref: str = "refs/heads/main",
    size: int = 100,
) -> dict:
    accessed = day if accessed_day is None else accessed_day
    return {
        "id": cid,
        "key": key,
        "ref": ref,
        "created_at": f"2027-01-{day:02d}T00:00:00Z",
        "last_accessed_at": f"2027-01-{accessed:02d}T00:00:00Z",
        "size_in_bytes": size,
    }


class FakeGh:
    def __init__(self, pages: list[dict], delete_results: dict[int, tuple[int, str]] | None = None):
        self.pages = pages
        self.delete_results = delete_results or {}
        self.calls: list[list[str]] = []

    def __call__(self, args: list[str]) -> subprocess.CompletedProcess:
        self.calls.append(args)
        if args[:2] == ["api", "--paginate"]:
            out = "\n".join(json.dumps(p) for p in self.pages)
            return subprocess.CompletedProcess(args, 0, out, "")
        if args[:3] == ["api", "-X", "DELETE"]:
            cid = int(args[3].rsplit("/", 1)[1])
            code, err = self.delete_results.get(cid, (0, ""))
            return subprocess.CompletedProcess(args, code, "", err)
        raise AssertionError(f"unexpected gh call {args}")

    def deletes(self) -> list[int]:
        return [int(a[3].rsplit("/", 1)[1]) for a in self.calls if a[:3] == ["api", "-X", "DELETE"]]


class ReadPionRev(unittest.TestCase):
    def test_reads_real_ci_workflow(self):
        rev = pc.read_pion_rev(CI_WORKFLOW)
        self.assertRegex(rev, pc.PION_SHA_RE)

    def test_rejects_missing_or_duplicate_rev(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "missing.yml"
            missing.write_text("name: CI\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                pc.read_pion_rev(missing)

            dup = Path(tmp) / "dup.yml"
            dup.write_text(f"env:\n  PION_REV: {CUR}\n  PION_REV: {OLD}\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                pc.read_pion_rev(dup)


class SelectStaleIds(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(pc.select_stale_ids([], CUR), [])

    def test_invalid_pion_sha_raises(self):
        with self.assertRaises(ValueError):
            pc.select_stale_ids([], "")
        with self.assertRaises(ValueError):
            pc.select_stale_ids([], "not-a-sha")

    def test_prunes_expired_cas_and_stdlib_and_keeps_newest_two_active(self):
        caches = [
            cache(1, f"pion-cas-Linux-X64-{OLD}-h1", 9),
            cache(2, f"pion-cas-Linux-X64-{CUR}-h1", 1),
            cache(3, f"pion-cas-Linux-X64-{CUR}-h2", 2),
            cache(4, f"pion-cas-Linux-X64-{CUR}-h3", 3),
            cache(5, f"pion-stdlib-Linux-X64-{OLD}-s1", 8),
            cache(6, f"pion-stdlib-Linux-X64-{CUR}-s1", 1),
            cache(7, f"pion-stdlib-Linux-X64-{CUR}-s2", 2),
            cache(8, f"pion-stdlib-Linux-X64-{CUR}-s3", 3),
        ]
        self.assertEqual(pc.select_stale_ids(caches, CUR), [1, 2, 5, 6])

    def test_prunes_expired_stdlib_even_without_current_stdlib(self):
        # Prebuilt Pion skips saving pion-stdlib for CUR; expired revisions are unreachable.
        caches = [
            cache(1, f"pion-stdlib-Linux-X64-{OLD}-s1", 1),
            cache(2, f"pion-cas-Linux-X64-{CUR}-h1", 2),
        ]
        self.assertEqual(pc.select_stale_ids(caches, CUR), [1])

    def test_git_keeps_newest_two_by_last_accessed_per_target(self):
        caches = [
            cache(1, f"pion-git-Linux-X64-{'1' * 64}", 1, accessed_day=5),
            cache(2, f"pion-git-Linux-X64-{'2' * 64}", 2, accessed_day=2),
            cache(3, f"pion-git-Linux-X64-{'3' * 64}", 3, accessed_day=3),
            cache(4, f"pion-git-Windows-X64-{'4' * 64}", 1),
            cache(5, f"pion-git-Windows-X64-{'5' * 64}", 2),
        ]
        self.assertEqual(pc.select_stale_ids(caches, CUR), [2])

    def test_tie_breaks_by_numeric_id(self):
        caches = [
            cache(9, f"pion-cas-Linux-X64-{CUR}-h1", 5),
            cache(10, f"pion-cas-Linux-X64-{CUR}-h2", 5),
            cache(100, f"pion-cas-Linux-X64-{CUR}-h3", 5),
        ]
        self.assertEqual(pc.select_stale_ids(caches, CUR), [9])

    def test_ignores_unknown_prefixes_and_non_main_refs(self):
        caches = [
            cache(1, "apt-native-6d6df3c03af3-108e9931f7b9e0c4", 1),
            cache(2, "gleam-cli-Linux-X64-1.19.2-abc", 1),
            cache(3, f"farview-release-helper-Linux-X64-{OLD}-x", 1),
            cache(4, f"windows-validation-cas-Windows-X64-vs2022-{OLD}-x", 1),
            cache(5, "pion-cas-Linux-X64", 1),
            cache(6, "pion-git-Linux-X64-short", 1),
            cache(7, f"pion-cas-Linux-X64-{OLD}-pr", 1, ref="refs/pull/46/merge"),
            cache(8, f"pion-git-Linux-X64-{'a' * 64}", 1, ref="refs/pull/46/merge"),
        ]
        self.assertEqual(pc.select_stale_ids(caches, CUR), [])

    def test_ci_workflow_pion_keys_match_pruner(self):
        text = CI_WORKFLOW.read_text(encoding="utf-8")
        keys = re.findall(r"^\s*key:\s*(pion-(?:cas|stdlib|git)-.+?)\s*$", text, re.MULTILINE)
        self.assertEqual(len(keys), 3, f"expected pion-stdlib, pion-git, pion-cas keys, got {keys}")
        for key in keys:
            sample = (
                key.replace("${{ runner.os }}", "Linux")
                .replace("${{ runner.arch }}", "X64")
                .replace("${{ env.PION_REV }}", CUR)
            )
            sample = re.sub(r"\$\{\{\s*hashFiles\([^)]*\)\s*\}\}", "0" * 64, sample)
            matched = bool(
                pc.PION_SCOPED_KEY_RE.fullmatch(sample) or pc.PION_GIT_KEY_RE.fullmatch(sample)
            )
            self.assertTrue(matched, f"key {sample!r} from {key!r} does not match prune regexes")


class PruneCaches(unittest.TestCase):
    def pages(self) -> list[dict]:
        return [
            {
                "total_count": 4,
                "actions_caches": [
                    cache(1, f"pion-git-Linux-X64-{'1' * 64}", 1, size=10),
                    cache(2, f"pion-git-Linux-X64-{'2' * 64}", 2, size=20),
                ],
            },
            {
                "total_count": 4,
                "actions_caches": [
                    cache(3, f"pion-git-Linux-X64-{'3' * 64}", 3, size=30),
                    cache(4, f"pion-git-Linux-X64-{'4' * 64}", 4, size=40),
                ],
            },
        ]

    def test_defaults_to_dry_run_without_deleting(self):
        gh = FakeGh(self.pages())
        summary = pc.prune_caches("o/r", CUR, run_gh=gh)
        self.assertEqual(gh.deletes(), [])
        self.assertFalse(summary["apply"])
        self.assertEqual((summary["stale"], summary["deleted"], summary["freed_bytes"]), (2, 0, 30))

    def test_apply_merges_pages_before_deleting(self):
        gh = FakeGh(self.pages())
        summary = pc.prune_caches("o/r", CUR, apply=True, run_gh=gh)
        self.assertEqual(gh.calls[0][:2], ["api", "--paginate"])
        self.assertIn("ref=refs/heads/main", gh.calls[0][2])
        self.assertEqual(gh.deletes(), [1, 2])
        self.assertEqual((summary["total"], summary["deleted"], summary["freed_bytes"], summary["kept"]), (4, 2, 30, 2))

    def test_404_is_skipped(self):
        gh = FakeGh(self.pages(), {1: (1, "gh: Not Found (HTTP 404)")})
        summary = pc.prune_caches("o/r", CUR, apply=True, run_gh=gh)
        self.assertEqual(gh.deletes(), [1, 2])
        self.assertEqual((summary["deleted"], summary["skipped_404"], summary["freed_bytes"]), (1, 1, 20))

    def test_other_error_raises(self):
        gh = FakeGh(self.pages(), {1: (1, "gh: Forbidden (HTTP 403)")})
        with self.assertRaises(pc.GhError):
            pc.prune_caches("o/r", CUR, apply=True, run_gh=gh)
        self.assertEqual(gh.deletes(), [1])

    def test_list_failure_raises(self):
        def gh(args: list[str]) -> subprocess.CompletedProcess:
            return subprocess.CompletedProcess(args, 1, "", "HTTP 500")

        with self.assertRaises(pc.GhError):
            pc.prune_caches("o/r", CUR, apply=True, run_gh=gh)


if __name__ == "__main__":
    unittest.main(verbosity=2)
