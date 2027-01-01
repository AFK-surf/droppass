#!/usr/bin/env python3
"""Build the Profile 4 proofs from a fresh, unmodified production extraction."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PION_REV = "052cf6d59dfa2d7e75afd29a7776168c477fe9b7"
AENEAS_REV = "2e3d4488280bb8a95411db81019a7854a784861f"
ROOTS = """
p4_keyset_integrity p4_activate_checked p4_update_checked p4_recovery_access
p4_check_root_keys p4_endorsement_fields p4_keyset_fields p4_recovery_fields
p4_device_fields hybrid_box_value p4_accept_head p4_record_watermark
p4_record_version p4_check_record_write p4_aad_fields p4_record_domain_matches p4_read_from_head
""".split()
# Compiler-reported direct edges. This guards against a proved function being
# disconnected from its production caller while the extraction still builds.
CALLS = """
activate_keyset_cas verify_account_keyset p4_activate_checked
validate_keyset_update activate_keyset_cas verify_account_keyset p4_verify_recovery_endorsement p4_update_checked
verify_account_keyset p4_keyset_body_bytes p4_mldsa87_verify p4_verify_recovery_endorsement p4_keyset_integrity
p4_verify_recovery_endorsement recovery_endorsement_body p4_mldsa87_verify
recovery_endorsement_body p4_endorsement_fields p4_cbor_encode
open_recovery_envelope verify_account_keyset p4_recovery_access p4_derive_user_keys_from_root p4_check_root_keys
p4_keyset_body_bytes keyset_fields p4_cbor_encode
encode_account_keyset keyset_fields p4_cbor_encode
keyset_fields p4_device_fields hybrid_box_value p4_keyset_fields p4_recovery_fields
p4_read_committed p4_sha256_hex p4_read_from_head
p4_read_from_head p4_accept_head p4_match_object
p4_apply_commit p4_is_successor p4_mldsa87_verify p4_get_record_ver p4_check_record_write set_record_ver
p4_accept_record p4_open_record p4_get_record_ver p4_record_version set_record_ver p4_record_watermark
p4_seal_record p4_is_tombstone p4_record_aad p4_tombstone_aad
p4_open_record p4_record_aad p4_tombstone_aad p4_record_domain_matches
p4_record_aad p4_aad_fields p4_cbor_encode
p4_tombstone_aad p4_aad_fields p4_cbor_encode
""".strip().splitlines()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, cwd=HERE, capture=False):
    result = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def link(source, target):
    # Only update our own symlinks. Never replace a checkout or a Lake cache.
    if target.is_symlink():
        target.unlink()
    target.symlink_to(source.resolve(strict=True), target_is_directory=True)


def dependencies():
    pion = Path(os.environ["PION_SRC"]).resolve()
    if run("git", "rev-parse", "HEAD", cwd=pion, capture=True).strip() != PION_REV:
        raise SystemExit("Expected Pion " + PION_REV)
    run("git", "diff", "--quiet", "HEAD", "--", "lean", cwd=pion)
    lean = pion / "lean"
    if (lean / "lean-toolchain").read_bytes() != (HERE / "lean-toolchain").read_bytes():
        raise SystemExit("Lean toolchain differs from Pion")
    deps = HERE / ".deps"
    deps.mkdir(exist_ok=True)
    link(lean, deps / "pion")
    shutil.copyfile(lean / "lake-manifest.json", HERE / "lake-manifest.json")
    if "AENEAS_DIR" in os.environ:
        backend = Path(os.environ["AENEAS_DIR"]).resolve()
    else:
        checkout = deps / "aeneas-src"
        if not checkout.exists():
            run("git", "clone", "--filter=blob:none", "--no-checkout",
                "https://github.com/AeneasVerif/aeneas.git", checkout)
            run("git", "checkout", "--detach", AENEAS_REV, cwd=checkout)
        backend = checkout / "backends/lean"
    # Pion also publishes a prebuilt Aeneas seed without Git metadata.
    if (backend.parents[1] / ".git").exists():
        rev = run("git", "rev-parse", "HEAD", cwd=backend, capture=True).strip()
        run("git", "diff", "--quiet", "HEAD", "--", ".", cwd=backend)
    else:
        rev = (backend.parents[2] / "aeneas-rev").read_text().strip()
    if rev != AENEAS_REV:
        raise SystemExit("Expected Aeneas " + AENEAS_REV)
    link(backend, deps / "aeneas")
    lake = HERE / ".lake"
    lake.mkdir(exist_ok=True)
    if "LEAN_PACKAGES_SEED" in os.environ:
        link(Path(os.environ["LEAN_PACKAGES_SEED"]), lake / "packages")
        if "LEAN_SEED_OVERRIDES" in os.environ:
            shutil.copyfile(os.environ["LEAN_SEED_OVERRIDES"], lake / "package-overrides.json")
    elif not (lake / "packages").exists():
        imports = {name for src in (backend / "Aeneas", lean / "PionLean")
                   for path in src.rglob("*.lean")
                   for name in re.findall(r"^(?:public )?(?:meta )?import (Mathlib[.\w]*)",
                                          path.read_text(), re.M)}
        run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "env", "lean", "--version")


def check_callers(compiler):
    report = subprocess.check_output(
        [compiler, "query", "callers", "--locked", "--json", "packages/profile4"], cwd=REPO)
    calls = {f["fn"]: set(f["calls"]) for f in json.loads(report)["callers"]
             if f["pkg"] == "droppass_profile4"}
    reached = set()
    for line in CALLS:
        caller, *callees = line.split()
        missing = set(callees) - calls[caller]
        if missing:
            raise SystemExit(f"Missing calls from {caller}: {sorted(missing)}")
        print(f"PASS {caller} -> {', '.join(callees)}")
        reached.update(callees)
    if set(ROOTS) - reached:
        raise SystemExit(f"No caller check for {set(ROOTS) - reached}")


def extract():
    compiler = os.environ.get("PIONC", "pionc")
    if "git_rev=" + PION_REV not in run(compiler, "version", capture=True):
        raise SystemExit("Expected pionc at " + PION_REV)
    check_callers(compiler)
    # Never reuse generated sources across runs. Keep the translation for inspection.
    out = Path(tempfile.mkdtemp(prefix="extract-", dir=HERE / ".deps"))
    args = [arg for f in ROOTS for arg in ("--only", "droppass_profile4::" + f)]
    result = json.loads(run(compiler, "extract-lean", "--locked", "--json", "--out", out,
                            *args, "packages/profile4", cwd=REPO, capture=True))
    if not result["ok"]:
        raise SystemExit("Extraction failed")
    link(out, HERE / ".deps/generated")
    return out


def check_axioms(out):
    sources = sorted((HERE / "DropPass").rglob("*.lean"))
    names = []
    for path in [*sources, *out.rglob("*.lean")]:
        text = path.read_text()
        if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", text):
            raise SystemExit(f"Untrusted declaration in {path}")
        if path in sources:
            names.extend("DropPass." + n for n in re.findall(r"\b(?:theorem|lemma)\s+(\w+)", text))
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicate theorem list")
    check = HERE / ".deps/CheckAxioms.lean"
    modules = [".".join(p.relative_to(HERE).with_suffix("").parts) for p in sources]
    check.write_text("".join(f"import {name}\n" for name in modules) +
                     "".join(f"#print axioms {n}\n" for n in names))
    run("lake", "build", "DropPass")
    report = run("lake", "env", "lean", check, capture=True)
    found = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", report, re.M)
    free = re.findall(r"^'([^']+)' does not depend on any axioms", report, re.M)
    used = {a.strip() for _, deps in found for a in deps.split(",")}
    if sorted(free + [n for n, _ in found]) != sorted(names) or used - ALLOWED:
        raise SystemExit(f"Incomplete or nonstandard axiom report: {used - ALLOWED}")
    print(f"PASS {len(names)} theorems, {len(free)} axiom-free, dependencies {sorted(used)}")


if __name__ == "__main__":
    dependencies()
    check_axioms(extract())
