"""Verify every named theorem audit, with a fail-closed check."""
import re
import sys
from pathlib import Path
EXPECTED = {
  "CycleFourTokens": [
    "Cycle4Frame.rootTags_card",
    "Cycle4Frame.root_inj",
    "Cycle4Frame.tip_unique",
    "Cycle4Frame.outer_partner",
    "Cycle4Frame.edge_at",
    "Cycle4Frame.walk_preserves_parity",
    "Cycle4Frame.no_four_cycle_48"
  ]
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
for module in sys.argv[1:]:
    rows = re.findall(r"'Erdos934Subcubic\.([\w.]+)' depends on axioms: \[([^\]]*)\]", Path(f"{module}-audit.log").read_text())
    names = {n for n,a in rows}
    if names != set(EXPECTED[module]) or len(rows) != len(names):
        raise ValueError((module, rows))
    for n, a in rows:
        if not {x.strip() for x in a.split(",") if x.strip()} <= ALLOWED:
            raise ValueError((module,n,a))
    print(f"{module}: audited {len(rows)} named declarations")
