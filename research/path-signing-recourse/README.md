# A slack threshold for dynamic weighted path signing

Research branch. The static two-sparse Komlós question in [100 #390](https://github.com/Svyable/100/issues/390) remains separate. The [earlier adaptive construction](https://github.com/Svyable/100/issues/390#issuecomment-8191187957) forces half the old signs to change exactly at √2. This study concerns the effect of positive slack and the cost of a predetermined update sequence. No priority claim.

**Model.** Join two disjoint paths by inserting a column between their ends. Each column has Euclidean norm at most one. Multiply entries and the budget by √2, so squared norms are at most 2 and the budget is 2+d. The actual additive slack is d/√2. The path entries are magnitudes. On each path row and column negations make all entries nonnegative by propagating from an endpoint, preserving Hamming distances. The bridge may have either relative sign. Name its lighter end first. Single incident entries are always safe. Lean uses zero padding and counts edits only on actual old edges.

**Result.** Hard d m means some feasible initial signing requires at least m old flips after one feasible insertion. For d ≥ 0 this is equivalent to existence of one m-edge arm with incoming weights a_i, outgoing b_i, b_{-1}=1 and b_{i-1}+a_i > 2+d throughout (Phase.exactCriterion). Equality permits a cut. For positive d and m ≥ 1,

    32 d m² ≤ 1  implies Hard d m, and Hard d m implies d m² ≤ 6.

Thus the worst repair cost has order d^(-1/2) as d decreases to zero. At zero every m works. No optimal leading constant is claimed.

**Proof.** Choose the bridge sign to oppose the heavier endpoint load. At its lighter endpoint the magnitude is at most one. If necessary reverse the initial segment of that arm up to the first joint where the two magnitudes sum to at most the budget. All interior absolute loads are preserved. Without such a cut before m, the first m edges satisfy the displayed strict conditions. Conversely duplicate a rigid arm and use bridges (1,1) and (1,-1) alternately. All adjacent signs must oppose after accounting for polarity. Each snapshot is feasible. Any two opposite snapshots differ on exactly one entire arm. Even with arbitrary intermediate recoloring, each delete-insert pair costs at least m by the triangle inequality (Phase.switchCost). Keeping all signs during deletion attains it. This fixed stream works pathwise even for offline or randomized choices.

**Scale.** At edge i put x=m-i. The disk constraint gives
x²(a_i-1)+(x-1)²(b_i-1) ≤ 2 by completing squares (Phase.price). Adding with the joint inequalities telescopes, giving d sum_{x=1}^m x² ≤ 2m. Conversely set a_i=1+4(i+1)d, b_i=1-(4(i+1)+2)d. Each internal sum is 2+2d and the initial one is 2+4d. Squared norms are at most 2-4d+128m²d². At zero slack use the same construction with a sufficiently small positive parameter.

**Scope.** Gupta, Gurunathan, Krishnaswamy, Kumar and Singla, [Online Discrepancy with Recourse for Vectors and Graphs](https://arxiv.org/abs/2111.06308), SODA 2022, study amortized recourse, including graph orientation. This result imposes a tight budget on weighted paths. It does not contradict their larger discrepancy guarantees. The general Komlós result of Guo, Fang and Lu does not address edits between signings. No claim for arbitrary graph supports, insertion-only amortization or an optimal constant in the static problem.

Run bash check.sh with elan. The proof imports only Mathlib. Replay.lean is a separate verification driver adapted from the previous path package. Its kernel replay trusts imports. The six audits must match exactly.
