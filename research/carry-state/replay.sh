#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
math=$(cd "${1:?provide pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cd "$math"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$here"/*.lean; then exit 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export SRC="$here" OUT="$tmp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$OUT:$LEAN_PATH"
  cd "$OUT"
  cp "$SRC"/PeriodicArithmetic.lean "$SRC"/CarryState.lean .
  lean -DwarningAsError=true -o PeriodicArithmetic.olean PeriodicArithmetic.lean | tee periodic.log
  lean -DwarningAsError=true -o CarryState.olean CarryState.lean | tee carry.log
  cat periodic.log carry.log > axioms.log
  test "$(grep -c "depends on axioms:" axioms.log)" -eq 10
  if grep -E "depends on axioms:" axioms.log | grep -vE "\[propext(, Classical.choice)?(, Quot.sound)?\]$"; then exit 3; fi
  leanchecker -v PeriodicArithmetic
  leanchecker -v CarryState
  cat > BadMirror.lean <<'BAD'
import PeriodicArithmetic
example : PeriodicAudit.mirrorFloors.sum = 171 := by decide
BAD
  cat > BadRecurrence.lean <<'BAD'
import CarryState
example : CarryState.F 2 1 1 = 3 := by
  change CarryState.F (0+2) 1 1 = 3
  rw [CarryState.recurrence, CarryState.base_zero, CarryState.base_one]
  decide
BAD
  for f in BadMirror BadRecurrence; do
    set +e
    timeout 120 lean "$f.lean" > "$f.log" 2>&1
    rc=$?
    set -e
    test "$rc" -eq 1
    grep -F "proved that the proposition" "$f.log"
  done
'
