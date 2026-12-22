#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mode=${1:?base or leaf or final}
work=$(cd "${2:?work directory}" && pwd)
math=$(cd "${3:?mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export WORK="$work" MODE="$mode" LEAF="${4:-}"
if [[ "$mode" == base ]]; then
  donor=$(cd "${4:?donor checkout}" && pwd)
  test "$(git -C "$donor" rev-parse HEAD)" = 81aca251f1565b8f14d278031ca46970a0d6de3b
  python3 "$here/prepare.py" "$donor" "$work"
  (cd "$work"; python3 generate_packets.py)
fi
cd "$math"
lake env bash -c '
set -euo pipefail
cd "$WORK"
export LEAN_PATH="$WORK:$LEAN_PATH"
compile() {
  m="$1"; f="${m//.//}"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  leanchecker -v "$m"
}
base=DisjointGolombRulersRefutation
case "$MODE" in
base)
  for m in Defs Core Sound10 Reflection Cert57 Witness57 Witness57Mirror Witness57Half PacketCompose; do compile "$base.$m"; done
  compile Control
  # Control must really reject exhaustion of a known ruler.
  grep -F "actual_ruler_rejected_as_exhaustion" Control.log
  sha256sum "$base"/*.olean* > base.sha256
  ;;
leaf)
  sha256sum -c base.sha256
  test -f "$base/CertifiedHalf/$LEAF.lean"
  compile "$base.CertifiedHalf.$LEAF"
  ;;
final)
  sha256sum -c base.sha256
  for m in M0L52 M0L53 M0L54 M11L55 M11L56 M11L57 M11L60; do
     compile "$base.CertifiedHalf.$m"
  done
  compile Final57
  python3 - <<"PY"
import re
from pathlib import Path
p=Path("Final57.log").read_text()
for decl in ("DisjointGolombRulersRefutation.witness57_no_ten","DisjointGolombRulersRefutation.universal_golomb_ten_ge58"):
 m=re.search(r"\x27"+re.escape(decl)+r"\x27 (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",p)
 if m is None: raise SystemExit("missing audit: "+decl)
 if not set(filter(None,(x.strip() for x in (m[1] or "").split(",")))) <= {"propext","Classical.choice","Quot.sound"}: raise SystemExit("nonstandard audit: "+decl)
PY
  ;;
*) exit 2 ;;
esac
'
