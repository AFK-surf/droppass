#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
PIONC="${PIONC:-$(command -v pionc || echo "$HOME/.cache/shelf/pion-052cf6d5/bin/pionc")}"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

if [ ! -e "$SCRIPT_DIR/.deps/aeneas" ]; then
  mkdir -p "$SCRIPT_DIR/.deps"
  if [ -n "${AENEAS_LEAN_DIR:-}" ]; then
    ln -s "$AENEAS_LEAN_DIR" "$SCRIPT_DIR/.deps/aeneas"
  else
    git clone --filter=blob:none --no-checkout https://github.com/AeneasVerif/aeneas.git "$SCRIPT_DIR/.deps/aeneas-repo"
    git -C "$SCRIPT_DIR/.deps/aeneas-repo" sparse-checkout set backends/lean
    git -C "$SCRIPT_DIR/.deps/aeneas-repo" checkout 2e3d4488280bb8a95411db81019a7854a784861f
    ln -s aeneas-repo/backends/lean "$SCRIPT_DIR/.deps/aeneas"
  fi
fi

echo "[1/5] Running native Pion tests on packages/profile4..."
(cd "$REPO_ROOT" && "$PIONC" test packages/profile4 --json)

echo "[2/5] Extracting 28 pure kernel items to Lean 4 via pionc extract-lean --only..."
(cd "$REPO_ROOT" && "$PIONC" extract-lean \
  --only droppass_profile4::p4k_str_in_list \
  --only droppass_profile4::p4k_pin_matches \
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

echo "[3/5] Checking zero sorry / admit / bv_decide / native_decide / custom axiom..."
if grep -rnwE 'sorry|admit|bv_decide|native_decide|^axiom' "$SCRIPT_DIR/Models" "$SCRIPT_DIR/DropPassProofs"; then
  echo "FAIL: forbidden proof shortcut or custom axiom detected" >&2
  exit 1
fi

echo "[4/5] Building Lean 4 proofs (Pt, Px, Models, DropPassProofs)..."
(cd "$SCRIPT_DIR" && lake build Pt Px Models DropPassProofs)

echo "[5/5] Verifying #print axioms (only propext / Classical.choice / Quot.sound)..."
AXIOM_OUT="$(cd "$SCRIPT_DIR" && lake env lean CheckAxioms.lean)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|axiom '; then
  echo "FAIL: non-standard axiom detected" >&2
  exit 1
fi
echo "ALL GATES PASSED."
