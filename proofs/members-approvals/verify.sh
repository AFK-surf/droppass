#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
PION_REV="052cf6d59dfa2d7e75afd29a7776168c477fe9b7"
AENEAS_REV="2e3d4488280bb8a95411db81019a7854a784861f"
PIONC="${PIONC:-$(command -v pionc || true)}"
if [ -z "$PIONC" ]; then
  echo "FAIL: pionc not found; set PIONC to a pionc build at $PION_REV" >&2
  exit 1
fi
if ! "$PIONC" version | grep -q "git_rev=$PION_REV"; then
  echo "FAIL: expected pionc at $PION_REV" >&2
  exit 1
fi
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

if [ ! -e "$SCRIPT_DIR/.deps/aeneas" ]; then
  mkdir -p "$SCRIPT_DIR/.deps"
  if [ -n "${AENEAS_LEAN_DIR:-}" ]; then
    ln -s "$AENEAS_LEAN_DIR" "$SCRIPT_DIR/.deps/aeneas"
  else
    git clone --filter=blob:none --no-checkout https://github.com/AeneasVerif/aeneas.git "$SCRIPT_DIR/.deps/aeneas-repo"
    git -C "$SCRIPT_DIR/.deps/aeneas-repo" sparse-checkout set backends/lean
    git -C "$SCRIPT_DIR/.deps/aeneas-repo" checkout "$AENEAS_REV"
    ln -s aeneas-repo/backends/lean "$SCRIPT_DIR/.deps/aeneas"
  fi
fi
AENEAS_RESOLVED="$(cd "$SCRIPT_DIR/.deps/aeneas" && pwd -P)"
if [ -e "$AENEAS_RESOLVED/../../.git" ]; then
  if [ "$(git -C "$AENEAS_RESOLVED/../.." rev-parse HEAD)" != "$AENEAS_REV" ]; then
    echo "FAIL: expected Aeneas at $AENEAS_REV" >&2
    exit 1
  fi
  git -C "$AENEAS_RESOLVED" diff --quiet HEAD -- .
elif [ -f "$AENEAS_RESOLVED/../../../aeneas-rev" ]; then
  if [ "$(tr -d '[:space:]' < "$AENEAS_RESOLVED/../../../aeneas-rev")" != "$AENEAS_REV" ]; then
    echo "FAIL: expected Aeneas at $AENEAS_REV" >&2
    exit 1
  fi
else
  echo "FAIL: cannot verify Aeneas revision at $AENEAS_RESOLVED (expected git checkout or aeneas-rev file at $AENEAS_REV)" >&2
  exit 1
fi

if [ -n "${PION_SRC:-}" ]; then
  if [ "$(git -C "$PION_SRC" rev-parse HEAD)" != "$PION_REV" ]; then
    echo "FAIL: expected PION_SRC at $PION_REV" >&2
    exit 1
  fi
  git -C "$PION_SRC" diff --quiet HEAD -- lean
  PION_LEAN_SRC="$PION_SRC/lean/PionLean"
else
  if [ ! -e "$SCRIPT_DIR/.deps/pion-repo/lean/PionLean" ]; then
    mkdir -p "$SCRIPT_DIR/.deps"
    git clone --filter=blob:none --no-checkout --sparse https://github.com/AFK-surf/pion.git "$SCRIPT_DIR/.deps/pion-repo"
    git -C "$SCRIPT_DIR/.deps/pion-repo" sparse-checkout set lean
    git -C "$SCRIPT_DIR/.deps/pion-repo" checkout --detach "$PION_REV"
  fi
  if [ "$(git -C "$SCRIPT_DIR/.deps/pion-repo" rev-parse HEAD)" != "$PION_REV" ]; then
    echo "FAIL: expected cached Pion checkout at $PION_REV" >&2
    exit 1
  fi
  git -C "$SCRIPT_DIR/.deps/pion-repo" diff --quiet HEAD -- lean
  PION_LEAN_SRC="$SCRIPT_DIR/.deps/pion-repo/lean/PionLean"
fi
if [ -L "$SCRIPT_DIR/PionLean" ] || [ ! -d "$SCRIPT_DIR/PionLean" ] || ! diff -rq "$PION_LEAN_SRC" "$SCRIPT_DIR/PionLean" >/dev/null 2>&1; then
  rm -rf "$SCRIPT_DIR/PionLean"
  cp -R "$PION_LEAN_SRC" "$SCRIPT_DIR/PionLean"
fi

echo "[1/5] Running native Pion tests on packages/profile4..."
(cd "$REPO_ROOT" && "$PIONC" test packages/profile4 --json)

echo "[2/5] Extracting 30 pure kernel items to Lean 4 via pionc extract-lean --only..."
(cd "$REPO_ROOT" && "$PIONC" extract-lean \
  --only droppass_profile4::p4k_str_in_list \
  --only droppass_profile4::p4k_pin_matches \
  --only droppass_profile4::p4k_find_epoch_key_exact \
  --only droppass_profile4::p4k_has_epoch_key_for_sub_epoch \
  --only droppass_profile4::p4k_find_pin_index \
  --only droppass_profile4::p4k_find_member_index \
  --only droppass_profile4::p4k_count_owners \
  --only droppass_profile4::p4k_verify_key_against_pins_and_members \
  --only droppass_profile4::p4k_all_members_strictly_pinned \
  --only droppass_profile4::p4k_all_subs_in_members \
  --only droppass_profile4::p4k_verify_self_rotation_transition \
  --only droppass_profile4::p4k_change_member_role \
  --only droppass_profile4::p4k_mark_member_departed \
  --only droppass_profile4::p4k_batch_remove_and_rekey \
  --only droppass_profile4::P4K_APPROVAL_MAX_TTL_SECS \
  --only droppass_profile4::p4k_is_terminal_approval_status \
  --only droppass_profile4::p4k_approval_ttl_valid \
  --only droppass_profile4::p4k_approval_is_expired \
  --only droppass_profile4::p4k_submit_approval \
  --only droppass_profile4::p4k_decide_approval_cas \
  --only droppass_profile4::p4k_legacy_vault_kind_tag \
  --only droppass_profile4::p4k_encode_tagged_id_preimage \
  --only droppass_profile4::p4k_legacy_role_rank \
  --only droppass_profile4::p4k_member_role_rank \
  --only droppass_profile4::p4k_map_legacy_role \
  --only droppass_profile4::p4k_migrated_member_exists \
  --only droppass_profile4::p4k_migrate_members \
  --only droppass_profile4::p4k_merge_migrated_record \
  --only droppass_profile4::migration_step_index \
  --only droppass_profile4::p4_advance_migration \
  --out proofs/members-approvals packages/profile4 --json)

echo "[3/5] Checking zero sorry / admit / sorryAx / bv_decide / native_decide / unsafe / custom axiom..."
if grep -rnE '\b(sorry|admit|sorryAx|bv_decide|native_decide|unsafe)\b|^[[:space:]]*(private[[:space:]]+|noncomputable[[:space:]]+|local[[:space:]]+|protected[[:space:]]+)?axiom\b' "$SCRIPT_DIR/Models" "$SCRIPT_DIR/DropPassProofs" "$SCRIPT_DIR/Pt" "$SCRIPT_DIR/Px"; then
  echo "FAIL: forbidden proof shortcut or custom axiom detected" >&2
  exit 1
fi

echo "[4/5] Building Lean 4 proofs (Pt, Px, Models, DropPassProofs)..."
(cd "$SCRIPT_DIR" && lake build Pt Px Models DropPassProofs)

echo "[5/5] Verifying #print axioms against strict whitelist (propext, Classical.choice, Quot.sound)..."
AXIOM_OUT="$(cd "$SCRIPT_DIR" && lake env lean CheckAxioms.lean)"
echo "$AXIOM_OUT"
python3 - "$SCRIPT_DIR/CheckAxioms.lean" "$AXIOM_OUT" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
check_text = Path(sys.argv[1]).read_text()
expected = re.findall(r"^#print axioms\s+(\S+)\s*$", check_text, re.M)
report = sys.argv[2]
if not expected or len(set(expected)) != len(expected):
    raise SystemExit("FAIL: empty or duplicate theorem list in CheckAxioms.lean")
found = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", report, re.M)
free = re.findall(r"^'([^']+)' does not depend on any axioms", report, re.M)
seen = free + [name for name, _ in found]
if sorted(seen) != sorted(expected):
    missing = sorted(set(expected) - set(seen))
    extra = sorted(set(seen) - set(expected))
    raise SystemExit(f"FAIL: incomplete or mismatched axiom report (missing={missing}, extra={extra})")
used = set()
bad = set()
for _, deps in found:
    for item in deps.split(","):
        ax = item.strip()
        if not ax:
            continue
        used.add(ax)
        if ax not in allowed:
            bad.add(ax)
if bad:
    raise SystemExit(f"FAIL: non-standard axioms detected: {sorted(bad)}")
print(f"PASS {len(expected)} theorems, {len(free)} axiom-free, dependencies {sorted(used)}")
PY
echo "ALL GATES PASSED."
