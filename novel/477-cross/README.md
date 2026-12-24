# Crossing an earlier branch in one-edge growth

## Arbitrarily large mismatch

[Cross.largeGap](Solution.lean) gives the following independent choices
after every reachable prefix. For d ≥ 1 take three consecutive arms

    r = 2d−1 or 2d,   a = 2d+1 or 2d+2,   b = 2a−2 or 2a−1.

In particular (2d−1, 2d+1, 4d) realizes a gap of exactly d between
the last two half-lengths. Only the requested vertices are used.
This changes the growth order. It rebuilds the earlier arm instead of
assuming that an already finished prefix can always be repaired.

**Proof.** First reserve the middle vertex y by adding a new maximum
to the active vertex x. Keep x at zero and grow the r-arm there by
ordinary append-and-reflect steps. Now y lies exactly d ranks from
one end. The [two relocations](Double.lean) both use y.

1. Choose the orientation and apply Pivot.attach with h=a−1. It
   attaches a path of h+1 edges to y, leaving y at rank n+1 where n
   is the size in edges just before this operation.
2. The new size is n+h+1, so y is now h ranks from the high end.
   Apply the same rule with b=2h or 2h+1. Its first edge is the new
   spine edge yz and the remaining b edges form the arm at z.
   The endpoint z is active at zero.

The exact invariant is that the new distance from the high end equals
the length parameter of the last relocation. [DoubleTarget.lean](DoubleTarget.lean)
states it using the old and new ranks. The shape interpretation uses
the path profile and cut proof from [477-pivot](../477-pivot).

## Unbounded family with just one earlier leaf

[Cross.staircase](Solution.lean) takes any reachable prefix, then gives
three consecutive spine vertices arms of lengths

    1, 2k, 2k+2 or 2k+3    (every k ≥ 2).

The arm lengths are unbounded and the last two half-lengths
differ by exactly one. This operation can be repeated, with a single
ordinary spine step between triples. No spare vertices are introduced.

Here is the induction in [Stair.lean](Stair.lean). Form the first two
spokes L0 R1 and L0 R2, where R2 is the leaf. The remaining path starts
at R1 and ends at R(k+1), using left indices 1 through k and right
indices 3 through k+2. [Family.lean](Family.lean) lists the bases
k=2,3 and the following recursion. To increase k by two, append at
the right, left, right, left extremes. At the last step replace

    Lk R(k+3)   by   L(k+2) R(k+1).

The index sum stays 2k+3. The four fresh vertices now form the
continuation from R(k+1) through L(k+2), R(k+4), L(k+1) to R(k+3).
The proof checks all four intermediate steps. At size n=q+2k+2
the middle spine vertex R1 has rank q+k+1, or k+1 after reflection.
Apply [the earlier relocation](../477-pivot) with the corresponding
orientation to attach the final arm. Its root finishes at zero.


## Exact threshold for the smaller mismatch

The two adjacent arms 2,4 fail the [single relocation test](../477-pivot).
Rebuild from the preceding branch instead. In the two-row model below,
the **smallest preceding arm is exactly five**, for both 2,4 and 4,2.
No bare spine steps or extra leaves are needed.

[Cross.cross](Solution.lean) works from any Clock history with q edges
and active rank zero, including the singleton. It appends 13 edges.
The old labels increase by six. The three consecutive spine vertices
in the 5,2,4 case have final labels 6, q+9, 0. The arms in order are

* 6 to q+7 to 5 to q+11 to 3 to q+10,
* q+9 to 4 to q+8,
* 0 to q+13 to 1 to q+12 to 2.

For 5,4,2 the spine is 6, q+11, 0. Both shapes are specified as
four ordinary paths in [Target.lean](Target.lean). The output is again
active at zero, so append a new maximum, reflect and repeat with either
choice. This gives arbitrary finite strings of these blocks. The
construction replans the earlier arm. It does not require that the
previous five-edge arm be present unchanged at an intermediate time.

## Proof

Start with old labels 0 through q. Put the new low vertices at −i and
the new high vertices at q+j before translating back to nonnegative
ranks. A new edge (i,j) has length q+i+j. The parameter q disappears
from all exchange tests. Keep the low vertex 0 as the sole contact
with the earlier tree. To grow either row append at the opposite
extreme, reflecting if necessary. Then exchange at most one pair of
the same sum. [Cross.universal](Lift.lean) lifts every such trace to a
Clock history. The proof transports all old edges through each change
of orientation. Checking a single value of q would not suffice.

Each intermediate list is ordered from the contact vertex. The
sprout check requires exactly one already visited endpoint per edge.
With the index bounds and edge count this spans the two rows and has no
cycle. This is the graph interpretation of the checked condition.
The checker also verifies both edge permutations at each move. The
output edge-weight permutation follows from Pivot.spectrum.

## Sharp scope

[Cross.minimum](Minimum.lean) uses two rows and does not even require
a growth history for the exclusions. For a preceding arm c, put
A=4+floor(c/2), B=4+ceil(c/2). The three spine indices are left 0,
right y and left A. This is the bipartition forced by alternation,
with the last spine vertex active. The first two sums are y and A+y.
Spend the other indices and sums once, walking outward on each arm.
The recursion Assign states existence of these choices. The Boolean
search is proved equivalent and its ten negative and two positive cases
are checked by the Lean kernel. The threshold concerns the minimum.
There is no monotonicity claim for c greater than five.

The exclusions apply to arbitrary grafts preserving the earlier interval
and edges when q is at least the number of new edges. Indeed all new
lengths exceed q, so no two on one side can be joined. The contact
vertex must join the right side, and the terminal extreme is on the
left by parity. This last translation is a written argument.
Unrestricted trees may change the earlier interval or old edges.
No counterexample to gracefulness is claimed.

Run `bash novel/477-cross/check.sh` with Lean 4.36.0. The negative
control closes a cycle instead of introducing the last fresh vertex.
