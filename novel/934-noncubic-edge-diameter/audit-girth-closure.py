"""Verify every named theorem audit, with a fail-closed check."""
import re
import sys
from pathlib import Path
EXPECTED = {
  "GirthSevenShell": [
    "no_depth_five",
    "depth_four_label_eq_parent",
    "vertex_third_internal_le_four",
    "no_double_double_inner",
    "root_b_internal_g7"
  ],
  "GirthSevenWords": [
    "cycle8_words_divisible",
    "theta_words_divisible"
  ],
  "GirthSevenContacts": [
    "weighted_contact_budget",
    "contacts_card",
    "double_events_even",
    "same_contacts_card"
  ],
  "GirthSevenParity": [
    "opp_contacts_card",
    "extra_contacts_card",
    "no_girth_seven_51"
  ],
  "CycleFiveTokens": [
    "Cycle5Frame.rootTags_card",
    "Cycle5Frame.root_ball_cover",
    "Cycle5Frame.equal_tip_no_two_extensions",
    "Cycle5Frame.tip_outside_cycle",
    "Cycle5Frame.long_tip_image_card",
    "Cycle5Frame.no_five_cycle_51"
  ],
  "FullEndpoint": [
    "cycle_len_ge_six_of_51",
    "cycle_len_ge_seven_of_51",
    "cubic_fiftyone_impossible",
    "far_edges_of_49"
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
