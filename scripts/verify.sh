#!/usr/bin/env bash
# verify.sh — end-to-end verification driver for ddb-lock-rs.
#
# Runs the full proof chain:
#   1. Verify the Verus mirror crate (Verus + Z3 discharge VCs).
#   2. (Optional) re-emit Lean from Verus.
#   3. Build the Lean refinement chain (199 jobs).
#   4. Print the trust closure of the top theorem.
#
# Prerequisites:
#   - Lean 4 toolchain (elan auto-installs from `proofs/lean-toolchain`).
#   - Rust toolchain (1.75+; pinned in `Cargo.toml`).
#   - The Verus fork with the `emit-lean` backend on PATH as `cargo verus`.
#     Install from https://github.com/rupakm/verus per its README.
#   - Network access on first run (lake fetches mathlib + leslie from GitHub).
#
# Environment knobs:
#   REEMIT=1      Re-run `cargo verus verify -V emit-lean=...` to regenerate
#                 `proofs/generated/`. Default off; the committed artifacts
#                 are kept fresh.
#   SKIP_VERUS=1  Skip step 1 (useful when iterating on the Lean side).
#   SKIP_RUST=1   Skip the Rust test suite at the end.

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "==> ddb-lock-rs verify ($REPO_ROOT)"

# --- step 1: verus verification --------------------------------------------
if [[ "${SKIP_VERUS:-}" != "1" ]]; then
  echo "==> [1/4] Verifying the Verus mirror crate (cargo verus verify)..."
  cargo verus verify -p ddb-lock-core-verify
else
  echo "==> [1/4] SKIP_VERUS=1 — skipping verus verification."
fi

# --- step 2 (optional): re-emit Lean ---------------------------------------
if [[ "${REEMIT:-}" = "1" ]]; then
  echo "==> [2/4] Re-emitting Lean from Verus (REEMIT=1)..."
  cargo verus verify -p ddb-lock-core-verify -- \
    -V emit-lean=proofs/generated
else
  echo "==> [2/4] REEMIT not set — using committed proofs/generated/."
fi

# --- step 3: build the Lean chain ------------------------------------------
echo "==> [3/4] Building Lean proofs (proofs/, 199 jobs expected)..."
( cd proofs && lake update && lake build )

# --- step 4: print the trust closure ---------------------------------------
echo "==> [4/4] Trust closure of the top theorem:"
( cd proofs && \
  printf 'import DdbLockBridge.Refinement\n#print axioms DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized_at\n' \
  | LEAN_PATH="$(lake env printenv LEAN_PATH)" lean --stdin
)

# --- bonus: rust tests (orthogonal sanity check) ---------------------------
if [[ "${SKIP_RUST:-}" != "1" ]]; then
  echo "==> Running Rust tests (orthogonal to the proof, sanity check)..."
  cargo test --workspace
else
  echo "==> SKIP_RUST=1 — skipping Rust tests."
fi

echo "==> verify.sh: OK"
