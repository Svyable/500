#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
math=$(cd "${1:?provide pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$here"/{Spine,Example460,Extremal,Generated}.lean "$here"/registry.json "$here"/compose.py "$tmp/"
cd "$math"
lean --version | grep -F 'version 4.36.0,'
export OUT="$tmp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$OUT:$LEAN_PATH"
  cd "$OUT"
  cp Generated.lean expected.lean
  python3 compose.py
  cmp Generated.lean expected.lean
  for f in Spine Example460 Extremal Generated; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
    leanchecker -v "$f"
  done
  python3 - <<PY
import re
from pathlib import Path
logs = "\n".join(Path(f + ".log").read_text() for f in ("Spine", "Example460", "Extremal", "Generated"))
audit = re.findall(r"depends on axioms: \[([^\]]*)\]", logs)
assert len(audit) + logs.count("does not depend on any axioms") == 14
assert all(set(a.strip() for a in ax.split(",")) <= {"propext", "Classical.choice", "Quot.sound"} for ax in audit)
PY
  cat > BadLift.lean <<LEAN
import Spine
open ErdosGen
example : Lift EmptyPort FullPort := by
  exact lossy
LEAN
  set +e
  timeout 120 lean -DwarningAsError=true BadLift.lean > BadLift.log 2>&1
  rc=$?
  set -e
  test "$rc" -eq 1
  grep -F "Type mismatch" BadLift.log
'
