# Recovering order and counting the memory of an irreversible trace

**CLAIM under the repository convention.** Lean 4.36.0, Init only. No external Comparator or priority claim. The two main results are `Distinction.Joint.free_budget` and `Difference.extended_rigidity`. They use different hypotheses. The finite dynamics result does not assume a particular distance, and the distance result does not assume a deterministic transition.

## 1. Exact memory for an arbitrary word

Use the experiment in [Joint.md](Joint.md) with **both** transport and stopping removed. There are K ≥ 1 seeds, one deterministic update, the same prescribed visible word w of length n = N+1 on every run, strict growth of a single full-state score, and distinct final full states. Runtime hidden symbols are charged. Description length of the transition rule is free.

Let d be the first index of the longest suffix that also occurs starting strictly earlier, allowing overlap. If no nonempty suffix repeats, d = n. Let m(z) count visits to z in w and let p(z) count visits in the first d positions, excluding d. The least hidden inventory size is

$$
B_{\min}=\max_z\bigl(m(z)+(K-1)p(z)\bigr).
$$

In Lean K is written k+1. `cut_exists` supplies d, and `free_budget` states the equivalent per-symbol budget test. The witnesses for the upper and lower bounds are uniform in z.

**Lower bound.** If run A at time i meets run B at a later time j, determinism forces the entire suffix beginning at j to occur at i. Hence j ≥ d. Also B's terminal state occurs on A strictly before A finishes, so B finishes with smaller score. Select a run with maximum final score. Keep every position of that run and the first d positions of every other run. No two retained positions can coincide at unequal times by the preceding argument. Equal-time collisions would violate terminal decoding. Within each visible symbol all retained states therefore need distinct hidden slots.

**Attainment.** Number the branches 0 through K−1, and choose a positive backward shift g witnessing the repeated suffix. For the empty suffix use g=1. Keep all positions on branch 0 and the prefix on every other branch. When j ≥ d and b > 0, replace (b,j) by (b−1,j−g), iterating until a retained position is reached. This preserves the symbol and the score

$$
(K-1-b)g+j.
$$

The reduction commutes with taking the next position after reducing again. This is the step that allows overlapping copies. The score rises by one per transition and separates the K endpoints. Give each retained pair its index within its visible symbol's list. This is a deterministic runtime decoder. See `folded`, `next_fold` and `suffix_realize`.

For two seeds and the display 010101, the last four symbols already occur starting at zero. Thus d=2. Each symbol needs 3+1=4 slots. Transport or synchronized stopping would require 6. A constant word gives N+K as in Contrast.lean. A fresh final symbol prevents any saving.

## 2. Recovering an order without either pole

Let R be directed reachability, including zero steps. On a finite list covering X write P(x) and F(x) for the inclusive past and future. Distances and sizes count list multiplicities. For a partial order with unit weights use each point once.

$$
D(x,y)=|P(x)\triangle P(y)|+|F(x)\triangle F(y)|,
\qquad T(x)=|X|+|P(x)|-|F(x)|.
$$

The list length replaces |X| for repeated entries. The distance is a pseudometric, with zero exactly on mutually reachable pairs. The orientation is encoded by the equality case of

$$
T(x)+D(x,y)-T(y)=2(|P(x)\setminus P(y)|+|F(y)\setminus F(x)|).
$$

If x cannot reach y, x and y supply the two witnesses on the right. Thus the gap is at least four. If neither can reach the other, D is at least four.

### A test computed from the distance table

On the original labels, join x and y at positive distance if any test succeeds.

1. Their distance is below four.
2. They form a consecutive side of a tight triangle with both short sides positive. For example D(x,y)+D(y,z)=D(x,z).
3. Their distance is four and a third point z has different distances to the two points.
4. Their distance is five and the number of points z for which |D(x,z)−D(y,z)|=3 differs from one.

**Theorem.** If this graph is connected, any directed relation on the same inventory with the same distance table has exactly the original reachability relation or its reverse. Conversely both orientations give the same table. No extrema, grading or connectedness of the three-element-chain graph are assumed. Original edges and transition rates cannot be recovered from reachability in general.

*Why the tests work.* A tight triangle must be tight at each indicator coordinate. At the middle vertex this forces a chain, in one of its two orientations. Incomparable points at distance four exhaust their entire distance budget at their own two coordinates. The other coordinates must agree. In particular their distances to every third point coincide. The four-point star and antichain in `star_collision` show why admitting all pairs at distance four would fail.

**Why distance five works.** For an incomparable pair x,y at distance five, their own coordinates contribute four. Exactly one other point z contributes one, so z is comparable to exactly one of the pair. In the distances to z, the difference contributed by the x and y coordinates has magnitude two and the z coordinate adds one in the same direction. Every other coordinate agrees. For any third point w distinct from z, the x and y terms cancel, and z alone cannot produce a difference of three. Thus exactly one witness must exist. This proves the contrapositive test in Five.lean.

*Why the full order follows.* For any two candidate orders, take even the graph of **all** positive pairs comparable in both. At each vertex the tight-triangle test determines whether two incident directed comparisons point the same way along a walk. After fixing one edge, this propagates along the graph. The signed edge lengths are now clock increments. Connectivity makes the two clocks equal up to addition of a constant, so the displayed identity recovers all comparisons, even those outside the graph. See `shared_rigidity`, `turn_test`, `synchronize` and `extended_rigidity`. The isometry theorem `global_orientation` rules out a partial reversal by any inventory-preserving symmetry. One preserved strict comparison fixes the global sign.

For example the four-element fence a < b > c < d has no three-element chains and no least or greatest point. The three consecutive distances are 3, 4 and 3. The middle edge is forced since D(a,b)=3 and D(a,c)=5. Thus the whole order is recoverable up to reversal even though its strict betweenness relation is empty.

**Scope and prior art.** [Courcelle, Betweenness of partial orders, Theorem 3.5](https://www.numdam.org/articles/10.1051/ita/2020007/) studies recovery from ternary betweenness and B-minimality. [Hemion, §3.2](https://www.math.uni-bielefeld.de/~hemion/PosetsPhysics.pdf) discusses symmetric differences of past sets. The proof here uses both past and future, actual distances and the clock identity. A complete priority search remains open. Connectivity of the tests is sufficient. The count below measures how far it is from necessity.

### Independent enumeration

Run `python3 enumerate.py`. Each labeled poset is generated by adding the final point with admissible strict lower and upper sets. Counts are of labeled orders, grouped internally by exact labeled distance table. The unique column counts all orders whose only alternatives are their duals, including the one-order case.

| Points | Orders | Both poles | Tight triangles connected | Also short edges | Also four test | Also five test | Unique up to duality | Ambiguous |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|19|6|6|12|12|12|19|0|
|4|219|36|60|60|132|132|192|27|
|5|4,231|380|1,230|1,230|1,710|2,460|3,661|570|
|6|130,023|6,570|41,700|41,700|48,300|65,940|117,343|12,680|

The six-point gap is 51,403 uniquely recoverable orders missed by this sufficient test. The separate `verify_memory.py` exhausts deterministic partitions of run positions for 159 ternary-word/seed-count pairs, with two seeds through length four and three through length three. Neither computation is used as a Lean premise.

## 3. Additional frontiers

| Question | Checked progress | Limit or control |
|---|---|---|
|1. Distinction|All invariant pair readings on a bare set are uniform off the diagonal, `uniform_pairs`.|The normalized discrete metric exists. Distinction alone singles out no point.|
|2. CISI|Under the area prescription the index is Λ/[3(h+κ)], equal to Λ/(3h) exactly at κ=0 for positive Λ, h and h+κ, `curvature_test`.|κ denotes k/a². This is a choice of information.|
|3. Arrow|Strict rise on every edge iff acyclic, `rank_iff`. At most N−1 strict transitions among N states, `finite_budget`.|The three-cycle is asymmetric and has no ranking.|
|4. Recurrence and memory|The suffix formula removes both synchronization assumptions.|Expected gain and pathwise gain have distinct memory costs.|
|5. Polar orientation|A distance symmetry preserves or reverses the entire order under the connected test.|The sign is unresolved for a reversible table without a physical orientation datum.|
|6. Geometry from sources|In the assumed spherical lapse family two distinct positive roots fix mass and Λ, `parameters_unique`.|One root allows distinct parameter pairs. This does not derive an Einstein equation.|
|7. Trapping|Identical squared radial speed and index permit opposite expansion signs, `sign_blind`.|The signs are local. No identification of a global black-hole interior follows.|
|8. Saturation dynamics|For fixed positive Λ, equality of V(1−C)/C between two times is equivalent to equality of V(3h−Λ), `dust_iff`, when C=Λ/(3h).|With V=a³, h=H² this repackages the flat dust conservation law. Independent predictions require more input.|
|9. Recycling|For integer ledger drift D(i)=cumulative production−local reading, a reservoir confined to [0,C] exists iff D(i)−D(j)≤C for all i,j, `capacity_iff`.|A pulse returning to baseline at zero net production still needs capacity seven in `pulse_threshold`.|
|10. Geometry|Connected distance tests recover orientation up to reversal without global endpoints.|The star collision rules out general uniqueness.|

In [the spherical two-horizon model](https://arxiv.org/abs/1401.5180), the assumed lapse is 1−2m/r−Λr²/3. For distinct positive roots r,s, `two_radii` proves the converse as well as the forward identities Λ(r²+rs+s²)=3 and 6m=Λrs(r+s). With I=p r² the two indices sum to 1−Λrs/3 by `paired_index`. These are rational algebra formalizations with positive scale p. They do not prove a physical entropy assignment, instantiate π as rational, or supply a new gravitational law. The [FLRW apparent-horizon area assumption](https://arxiv.org/abs/hep-th/0501055) is separate from [Frangos's representative information estimate](https://zenodo.org/records/15694393).

## 4. Repeated rotation and the minimum gain

For the rational small rotations of Rotation.lean and any positive horizon, `margin_iff` proves the exact minimum score increment b²/K. The first step is the bottleneck. The gap above the first gain at time i equals 2b yᵢ xᵢ₊₁/K, nonnegative on the verified arc. This refines strict progress to a quantitative margin in the existing K+1 dimensional construction.

**Written extension, real plane rotations only.** Starting at (1,0), the best uniform gain over all fixed real angles is sin²(π/(2N))/K for N ≥ 1. By periodicity and reflection take the angle θ in [0,π/2]. The ith increment times K is sin θ sin((2i+1)θ). If every increment is positive then (2N−1)θ < π, since adjacent arguments differ by at most π and cannot skip the first nonpositive interval. For θ ≤ π/(2N) the first increment gives the bound. For larger θ and N ≥ 2 the last increment decreases, because its logarithmic derivative is cot θ + (2N−1)cot((2N−1)θ), negative at π/(2N) and strictly decreasing before π/(2N−1). At θ=π/(2N) both endpoints attain the bound, and all intermediate increments are at least as large. For N=1 the first step suffices. This optimization leaves general unitaries and minimal dimension at a prescribed margin open.

## Replay

Run `bash check.sh` here with the pinned toolchain, followed by `python3 enumerate.py` and `python3 verify_memory.py`. The checker builds in a fresh directory, invokes leanchecker on each module and rejects nonstandard theorem dependencies. Source declarations under namespace Difference are independent of the Distinction namespace.
