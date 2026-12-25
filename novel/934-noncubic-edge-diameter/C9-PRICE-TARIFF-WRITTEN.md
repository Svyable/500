# C9 outer-edge tariff: exact finite reduction, not a numerical theorem

The registered numerical endpoint is not upgraded by this note. The certified held bound remains
47 ≤ h₄(3) ≤ 49 at #507. The actual 48-edge C4, C5 and cubic C9-free reductions are separately
kernel-checked on #514. Every remaining obstruction must be C9-rooted and have girth at least six.

## Actual label and charge model

Write O for the outer vertices after removing the C9 and its distinct spokes; for y∈O let
q_y be its number of adjacent distinct spokes, d_y=3−q_y its outer degree, ℓ_y its number
of raw cycle labels (each double-spoke attachment contributes two), and p_y the number of
distinct raw labels reached through one direct-spoke edge then an attachment to y.
For an actual outer edge uv, near-edge distance ≤3 to every cycle edge gives a cover by
arcs of four indices from directly attached labels, two indices from labels of third outer
neighbors, and two indices from direct-spoke path labels. The third-neighbor sets exclude
the other endpoint. Therefore, with M_y=Σ_{z∈N_O(y)} ℓ_z,

  9 ≤ 4(ℓ_u+ℓ_v)+2((M_u−ℓ_v)+(M_v−ℓ_u))+2(p_u+p_v)
    = 2[(ℓ_u+M_u+p_u)+(ℓ_v+M_v+p_v)].

The right side is even, so 10 is the actual integer demand. This is the vertex-price
mechanism. An endpoint's label count is not the number of its distinct spokes.

Summing over actual outer edges, the exact aggregate right-hand side is

  8 Σ_y d_y ℓ_y − 2 Σ_{uv∈E(O)}(q_u ℓ_v+q_v ℓ_u) + 2 Σ_y d_y p_y.

Since ℓ_y>0 or p_y>0 implies d_y≤2, write R=Σℓ_y and P=Σp_y:
10|E(O)|≤16R+4P. For m distinct spokes, t actual direct-spoke edges,
R+2t≤2m and P≤2t. These follow from the actual cubic degree partition
c_r+s_r+o_r=3 at each distinct spoke (cycle multiplicity c_r≥1, direct
degree s_r, outside degree o_r): c_r o_r+s_r≤2. For each direct-spoke
edge rs, c_r o_s+c_s o_r≤2. Thus 10(39−3m+t)≤32m−24t, equivalently
390+34t≤62m. This excludes m≤6; forces t≤1 for m7, ≤3 for m8, ≤4 for m9.
This proof is staged in CycleNineOuterCharge/CycleNineOuterParity/CycleNineSpokeBudget;
do not treat it as certified before exact-head warning-fatal build and fresh kernel replay.

## Exact per-index tariff

For each cycle edge i,i+1, a child y has Boolean direct-cover flag if any raw label
of y is in {i−1,i,i+1,i+2}, or a direct-spoke path label meets {i,i+1}. Its third-cover
flag says a raw label meets {i,i+1}. Every actual outer edge must receive a flag from
an endpoint or a distinct third outer neighbor. An endpoint site pays at most d_y edges,
a third site at most 2d_y edges. Hence

  |E(O)| ≤ Σ_y d_y [direct-cover(i,y)] + 2d_y [third-cover(i,y)]

for every i. These are Boolean union flags, not counts of possibly duplicated raw labels.
No averaging over i is required: reject on any failed i.

The global parity price also gives a nonnegative upper budget on the sum of edge costs
w(u,v)=q_u ℓ_v+q_v ℓ_u:

  Σ_{uv∈E(O)} w(u,v) ≤ 4Σ d_yℓ_y + Σ d_y p_y − 5|E(O)|.

For any partial frame, selecting d_y cheapest possible edge costs at each y gives
a lower bound on twice this sum. If that exceeds twice the budget, reject. To delete
a candidate uv, include its cost at both endpoints and choose the cheapest remaining
d_u−1,d_v−1 slots; other vertices keep their existing lower bounds. This is sound even
when cheapest choices are not jointly compatible (they can only underestimate).
The portable checker iterates this deletion criterion to a fixed point and retains
the old exact optimistic far test and complete outer DFS. No untrusted SAT result.

## Independent finite controls

Direct-frame and child-label enumeration is unchanged from the previous exact
288,062-frame search, including canonical coordinate coverage and positive Heawood
completion, GQ noFar, and C5/C10 negative controls. The per-index tariff alone rejects
raw child frames (m=5..9): 9,301,6317,47041,216053. Surviving counts:
0,0,42,1005,17294. The previous optimistic test leaves 42,976,16069 for m7/8/9.
The cheapest-slot parity cost tariff rejects another 12,51,86 respectively.
The actual m7 reduced DFS independently exhausted 30 frames and 19,868 nodes,
zero completed cubic leaves. All counts are exact integers; complete nine-shard
replay is a separate CI receipt. This is an arithmetic/pruning certificate design,
not yet a kernel replay of every finite frame.

The structural m7 smaller-slack and arc-tiling cuts are written research only;
they are not used to silently delete frames from this checker.
