set -euo pipefail
export LEAN_PATH=.
lean --version
node compile.mjs > Table.lean
if grep -En '\b(sorry|admit|native_decide|sorryAx|axiom)\b' Core.lean Game.lean Table.lean Solution.lean; then exit 1; fi
for f in Core Game Table Solution; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
done
python3 - <<'PY'
import re
rows = re.findall(r"'Matching\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",open("Solution.log").read())
assert {n for n,_ in rows} == {"exact_value","optimal","upper","strict_bound","weighted"}, rows
for _,s in rows:
    assert set(s.replace(' ','').split(',')) <= {'','propext','Classical.choice','Quot.sound'},s
PY
