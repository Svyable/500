# Boundary signature: exposing a hidden gluing premise

Candidate, awaiting exact-head Lean CI and replay. This is a reusable finite-interface lemma, not a claim of new mathematical priority or a resolution of Erdős #1168. The finite palette renaming step uses Mathlib's `Equiv.Perm.exists_extending_pair`.

* Two assignments on a finite boundary are in the same palette-permutation orbit iff the equality relations agree. The palette may be infinite.
* If each triple is wholly supported on its assigned piece, the union has a non-monochromatic colouring iff the two pieces admit colourings with the same boundary signature.
* A one-point or empty boundary automatically agrees. A two-point equality-vs-inequality control rules out arbitrary assignment alignment.

A separate written, computationally checked 17-vertex host-graph control using chained K₆-minus-edge gadgets is described in the playbook #469. That graph's failure is not a claim of certification in this module. The infinite construction required by #1168 remains open.
