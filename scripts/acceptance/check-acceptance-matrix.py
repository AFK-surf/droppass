#!/usr/bin/env python3
"""Check the final acceptance matrix and summarize platform PASS counts and evidence SHAs."""
import argparse
from pathlib import Path
import re

PLATFORMS = (
    ("macos", 3),
    ("windows", 4),
    ("linux", 5),
    ("web", 6),
    ("cli", 7),
)
SHA_PATTERN = re.compile(r"(?<![0-9a-fA-F_])([0-9a-f]{7,40})(?![0-9a-fA-F_])")


def extract_shas(text):
    """Return unique commit-like lowercase hex SHAs (requiring at least one a-f letter)."""
    found = []
    for match in SHA_PATTERN.finditer(text):
        token = match.group(1)
        if re.search(r"[a-f]", token) and token not in found:
            found.append(token)
    return found


def sha_matches(cited, candidate):
    return candidate.startswith(cited) or cited.startswith(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--matrix",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "final-acceptance-checklist.md",
        help="Path to final-acceptance-checklist.md",
    )
    parser.add_argument(
        "--candidate-sha",
        help="Expected candidate commit SHA (7-40 hex chars); reports rows whose evidence SHA differs",
    )
    args = parser.parse_args()

    matrix = args.matrix
    expected_ids = [f"F{number:03d}" for number in range(1, 91)]
    rows = []
    for line in matrix.read_text().splitlines():
        if not re.match(r"^\| F\d{3} \|", line):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) != 8:
            raise SystemExit(f"{cells[0]} has {len(cells)} columns, expected 8")
        rows.append(cells)

    if [row[0] for row in rows] != expected_ids:
        raise SystemExit("Expected F001 through F090 exactly once and in order")

    no_evidence = [row[0] for row in rows if not any(row[3:])]
    explicit_limitations = [
        row[0] for row in rows
        if re.search(r"\b(?:pending|skip|fail|fixture only|still lack|still requires)\b|待正式|待实机",
                     " ".join(row[3:]), re.IGNORECASE)
    ]
    # These rows are gated on external prerequisites and have no qualifying run.
    untested_ids = {"F019", "F087", "F089"}
    if not untested_ids.issubset(explicit_limitations):
        raise SystemExit("An untested row lost its blocker. Confirm evidence and update its status.")

    unclassified = set(no_evidence)
    limited_ids = set(explicit_limitations) - untested_ids - unclassified
    passed_ids = set(expected_ids) - limited_ids - untested_ids - unclassified

    print(f"{len(rows)} rows present, including 87 original and 3 supplemental")
    for label, ids in (
        ("Passed", passed_ids),
        ("Limited", limited_ids),
        ("Untested", untested_ids),
        ("No evidence/status", unclassified),
    ):
        print(f"{label} ({len(ids)}): {', '.join(sorted(ids)) or 'none'}")

    platform_pass = {
        name: sum(1 for row in rows if re.search(r"\bPASS\b", row[index]))
        for name, index in PLATFORMS
    }
    print(
        "Platform PASS counts: "
        + ", ".join(
            f"{name}={platform_pass[name]}"
            for name in ("web", "macos", "windows", "linux", "cli")
        )
    )

    if args.candidate_sha:
        candidate = args.candidate_sha.strip().lower()
        mismatched = []
        for row in rows:
            evidence = " ".join(row[3:]).strip()
            if not evidence:
                continue
            shas = extract_shas(evidence)
            stale = [s for s in shas if not sha_matches(s, candidate)]
            has_candidate = any(sha_matches(s, candidate) for s in shas)
            if not has_candidate or stale:
                detail = ",".join(shas) if shas else "no-sha"
                mismatched.append(f"{row[0]}({detail})")
        print(
            f"Evidence SHA != {candidate} ({len(mismatched)}): "
            + (", ".join(mismatched) or "none")
        )

    if unclassified:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
