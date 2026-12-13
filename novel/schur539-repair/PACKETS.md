# Multi-endpoint repair charge

Strengthens the earlier one-pair written/computational obstruction. No new
Schur record, no global nonexistence claim. Credit for the two length-538
words remains Adam McKenna (CC BY 4.0; see check.py).

For the color j of 539, let P_j be all old complementary color-j pairs.
They are disjoint. Every repaired coloring hits every P_j, so incurs
|P_j| repairs in old color j. Choose a packet Q of two or three of these
pairs. For each pair select an endpoint x that actually changes and its
new color k != j. There are 10 choices per pair. Each chosen endpoint
imposes all old color-k blocker pairs (including the doubled singleton).
For a fixed k, take the union of blockers over the chosen endpoints with
new color k, and pack a vertex-disjoint matching in that union. Every
matching edge must be hit; do not add overlapping obligations from different
endpoints. Take the larger of this matching and any single endpoint's
matching. Sum these charges across distinct old colors k, add the base
charge in old color j, then minimize over all 10^|Q| assignments.
This proves the finite lower bound without requiring all repairs to be
among the chosen endpoints or any modular/reflection structure.

| j | A | B |
|---|---:|---:|
|1|78|77|
|2|61|64|
|3|47|51|
|4|49|53|
|5|49|51|
|6|79|71|

Thus every valid 539 word differs from A at >=47 positions and B at >=51.
These are seed-specific Hamming lower bounds, not exact distances, and
they are not a universal upper bound on S(6). The fixed packets and all
assignments are checked in check_packet.py, including Python -O. The
general class-separated disjoint-obligation lemma in PacketCharge.lean is
a new Lean formulation, pending exact-head CI. The numeric calculation
is not yet a Lean certificate. To reuse for #460, one must separately prove
same-endpoint coverage and within-class disjointness; the clone inherits
only the charge argument, not the hypotheses.
