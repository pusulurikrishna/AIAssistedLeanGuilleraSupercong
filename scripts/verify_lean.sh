#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean source headers and file sizes ==="
python3 scripts/check-lean-sources.py

echo "=== 2. Checking for forbidden sorry / admit / custom axiom / native_decide ==="
if grep -rnE '^[[:space:]]*(sorry|admit|axiom[[:space:]])|native_decide' GuilleraSupercong GuilleraSupercongProof.lean Solution.lean; then
  echo "FAIL: Forbidden declaration or native_decide found!"
  exit 1
fi
echo "OK: Zero sorry / admit / custom axiom / native_decide in solution modules."

echo "=== 3. Building GuilleraSupercongProof and Solution ==="
lake build GuilleraSupercongProof Solution

echo "=== 4. Running kernel axioms audit ==="
AUDIT_OUT="$(lake env lean GuilleraSupercong/AxiomAudit.lean 2>&1)"
echo "$AUDIT_OUT"
if echo "$AUDIT_OUT" | grep -qE "sorryAx|error:"; then
  echo "FAIL: Axiom audit reported sorryAx or error."
  exit 1
fi
for thm in \
  "'GuilleraSupercong.GuilleraSupercongUnconditional.guillera_zudilin_supercongruence_10' depends on axioms" \
  "'GuilleraSupercong.GuilleraSupercongUnconditional.guillera_zudilin_supercongruence_11' depends on axioms" \
  "'GuilleraSupercong.FiniteDilog.five_mul_sum_alt_centralBinom_div_sq_eq_zero' depends on axioms"
do
  if ! echo "$AUDIT_OUT" | grep -q "$thm"; then
    echo "FAIL: Theorem dependency could not be verified: $thm"
    exit 1
  fi
done
AXIOM_LINES="$(echo "$AUDIT_OUT" | tr '\r\n' '  ' | grep -oE 'depends on axioms:[^]]*\]')"
if [ -z "$AXIOM_LINES" ] || echo "$AXIOM_LINES" | grep -vqE '^depends on axioms:[[:space:]]*\[propext,[[:space:]]*Classical\.choice,[[:space:]]*Quot\.sound\]$'; then
  echo "FAIL: Unexpected or non-standard axiom dependency!"
  exit 1
fi

echo "=== ALL LEAN GATES PASSED ==="
