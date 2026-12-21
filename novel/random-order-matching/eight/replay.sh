set -euo pipefail
export LEAN_PATH=.
lean --version
lean -j1 --root=palomar -DwarningAsError=true -o Challenge.olean palomar/Challenge.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c99 -O2 Ordered.c -o "$tmp/ordered"
"$tmp/ordered"
node compile.mjs > Table.lean
node compile.mjs --quotient-flow > QuotientFlow.lean
node compile.mjs --subtree-fixture > SubtreeValue.lean
if grep -En '\b(sorry|admit|native_decide|sorryAx|axiom)\b' Core.lean Game.lean Table.lean Solution.lean PolicyBridge.lean QuotientBridge.lean FlowLedger.lean QuotientFlow.lean SubtreeValue.lean SubtreeBridge.lean; then exit 1; fi
for f in Core Game Table Solution PolicyBridge QuotientBridge FlowLedger QuotientFlow SubtreeValue SubtreeBridge; do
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
quotient = re.findall(r"'MatchingBridge\.([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",open("QuotientBridge.log").read())
assert {n for n,_ in quotient} == {
    "Relabel.play_eq", "Covers.relabel", "Covers.split", "Covers.copies", "Covers.observe",
    "policy_claim_of_covers", "checked_swap", "rejected_wrong_mask", "table_of_inverse",
    "swap_computed", "EdgeOK.row_perm", "checked_terminal_edge", "rejected_terminal_edge",
    "checkEdge_sound", "policy_claim_of_saturated_cover", "worlds_weight",
    "world_mem_of_relabel", "policy_claim_of_distinct_saturated_paths",
}, quotient
for _,s in quotient:
    assert set(s.replace(' ','').split(',')) <= {'','propext','Classical.choice','Quot.sound'},s
for file, expected, prefix in [("FlowLedger.log", {"checkFlow_sound", "terminals_from_actual_graphs"}, r"MatchingBridge\."),
                               ("QuotientFlow.log", {"exactTerminalRows", "verifiedFlow", "rootCount"}, ""),
                               ("SubtreeBridge.log", {"actual_subtree_cover", "actual_subtree_optimum", "actual_subtree_attained"}, r"MatchingBridge\.")]:
    found = re.findall(r"'" + prefix + r"(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",open(file).read())
    assert {n for n,_ in found} == expected, found
    for _,s in found:
        assert set(s.replace(' ','').split(',')) <= {'','propext','Classical.choice','Quot.sound'},s
PY
