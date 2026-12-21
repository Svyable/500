set -euo pipefail
export LEAN_PATH=.
lean --version
lean -j1 --root=palomar -DwarningAsError=true -o Challenge.olean palomar/Challenge.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c99 -O2 Ordered.c -o "$tmp/ordered"
"$tmp/ordered"
node compile.mjs > Table.lean
if grep -En '\b(sorry|admit|native_decide|sorryAx|axiom)\b' Core.lean Game.lean Table.lean Solution.lean PolicyBridge.lean; then exit 1; fi
for f in Core Game Table Solution PolicyBridge; do
  lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
done
python3 - <<'PY'
import re
rows = re.findall(r"'Matching\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",open("Solution.log").read())
assert {n for n,_ in rows} == {"exact_value","optimal","upper","strict_bound","weighted"}, rows
for _,s in rows:
    assert set(s.replace(' ','').split(',')) <= {'','propext','Classical.choice','Quot.sound'},s
bridge = re.findall(r"'MatchingBridge\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",open("PolicyBridge.log").read())
assert {n for n,_ in bridge} == {"pathScore_plays","policy_bound","actual_policy_bound"}, bridge
for _,s in bridge:
    assert set(s.replace(' ','').split(',')) <= {'','propext','Classical.choice','Quot.sound'},s
PY
