# Patterson 5.4.4 for two leg lengths

**[Patterson.allDoubledFree](AllDoubled.lean)** proves zero-rotatability for
every positive n, p and k with p legs of length 2n and k legs of length n.
This includes one short leg and arbitrarily many doubled legs.

### Reflect the blocks

In the remaining fan let q denote the number of pairs to be formed. For
each odd j between 1 and 2q, keep the even block 2q+1−j attached to the
hub. Join its tip to the tip of block j and remove the hub edge of j.
These pairs partition the first 2q blocks. The removed weights are jn,
and the new weights are |2q+1−2j|n. Their coefficients are odd, positive
and below 2q. Two equal absolute values would give equal indices or two
odd indices summing to the odd number 2q+1. Thus the same weights recur
exactly once. For q=2 the joins exchange weights n and 3n.

[Cross.lean](Cross.lean) proves the arithmetic. [Fusion.lean](Fusion.lean)
uses a different block permutation only at the joining edges. The seed
proofs still handle the hub, the chosen vertex and the exceptional small
lengths. The previous sharp bound applies to pairs {j,2j}, which imposed
equality of the gained and lost weight for each individual pair.

### Earlier bounds

[Frontier.lean](Frontier.lean) proves **Patterson.allDoubledSurplus**.
For every t ≥ 0 put k₀ = 1, kₜ₊₁ = 4kₜ + 2t − 1 and pₜ = kₜ + t.
Every positive n works with pₜ legs of length 2n and kₜ of length n.
The pairs (p,k) begin (1,1), (4,3), (15,13), (58,55). Thus doubled legs
can outnumber short legs by any prescribed amount.

**Patterson.hasPairs_iff** gives a sharp limit on the construction.
Write C(0)=0 and C(K)=⌊K/2⌋−⌊K/4⌋+C(⌊K/4⌋) for K>0.
The largest number of disjoint pairs {j,2j} in 1,…,K is C(K).
Pair all j in (K/4,K/2] and recurse on the first quarter. Conversely,
every edge outside that quarter touches this same middle interval.
Charging it there and recursing gives a vertex cover of the same size.
An injection of more pairs into that cover would violate the pigeonhole
principle. For K=2p+k−1 < 4^d, the resulting limit is p−k ≤ d−1.
The family above attains it at d=t+1. This bounds the disjoint pairing
method only. It gives no obstruction to other graceful labelings.

[AllDoubled.lean](AllDoubled.lean) proves **allDoubledCapacity** for
p,k ≥ 1 and p ≤ C(2p+k−1). **allDoubledLog** gives the sufficient bound
k ≥ p+t when p ≤ 4^t. **allDoubledBalanced** handles equal multiplicities
1,3,11,43,… . These improve the earlier linear criterion below.

[AllDoubled.lean](AllDoubled.lean) proves **Patterson.allDoubled**.
For n ≥ 1, p ≥ 1 and k ≥ 2p−1, every vertex of the spider with p legs
of length 2n and k legs of length n can receive zero. Both multiplicities
can grow without bound. For p = k = 1 the same proof gives a path.

[Turn.lean](Turn.lean) proves **Patterson.allBelowDouble**.
For k ≥ 2 legs of length n and one leg of positive length a ≠ n,
the entire range a < 2n works. The doubled case above gives equality too.

The construction adapts the skipped odd entry from [PR #266](https://github.com/Svyable/500/pull/266).
Write n = 4q+r. Omit q+1 on the odd strand of the descending block.
The next path has length 2q+(n mod 2). Its initial deficit is 1 for
r = 0, 1 and 0 for r = 2, 3. Its final deficit is q minus its initial
deficit. Thus the hub edge fills the missing sum and returning the
omitted entry produces sum n. A prescribed tail completes the path.
The endpoint pair starting at 1 follows by prepending four vertices
at a time to four small paths. The argument applies for n ≥ 9.
An explicit path covers n = 8 and the preceding result covers n ≤ 7.

[Return.lean](Return.lean) proves **Patterson.belowDoubleReturn**.
For k ≥ 2 equal legs of length n and one positive leg of length a ≠ n,
every target works for a < 2n whenever n ≡ 2 mod 4 or n ≤ 7.

The only missing target in the earlier argument was the first vertex
on a repeated leg at a = 4 floor((n−1)/2). For n = 4t+2 this gives
a = 8t. Take three copies of the reversed Walecki block on 2t+1
vertices in deficit coordinates. Join two, reverse the result, join
the third and reverse again. The resulting path has deficit zero
at index 4t+1, hub deficit 2t at index 4t+2 and final deficit t.
Append a path of length 6t−1 starting at 2t+1. This works for t ≥ 2
and the insertion inequality is sharp, with 6t+1 < 2t+n.
Explicit paths take care of n = 5, 6, 7. Each path works for every k.

[Seam.lean](Seam.lean) proves **Patterson.belowDouble**. For k ≥ 2
copies of n and a single positive a ≠ n with a < 2n, the result holds
if a ≠ 4 floor((n−1)/2). This arithmetic restriction comes from the
construction. It is separate from Patterson's exception.

[Main.lean](Main.lean) proves **Patterson.oneOutlier**. Take k ≥ 2 legs
of length n ≥ 1 and one leg of positive length a. If a < n or a = n+1,
every vertex can receive zero in a graceful labeling. There is no bound on
k or n. In particular the short leg may be arbitrarily shorter.

The model is [Mixed.ZeroRotatable](../477-mixed/Arbitrary.lean).
The differing leg or group of doubled legs is listed first. All vertices, including every vertex
of every repeated leg, are quantified. Labels are injective in 0,…,q,
where q is the number of edges. The q absolute edge differences are
injective and therefore fill 1,…,q. The construction first proves the
indexed version and transports the parent map to the list model in
`toList`.

## Scope and attribution

[Patterson's 2017 thesis, §5.4, Conjecture 5.4.4](https://cardinalscholar.bsu.edu/server/api/core/bitstreams/b44ff232-a480-4d64-aa44-8dff4535e28c/content#page=28)
excludes **every** spider with one three-edge leg and all other legs
of length one. Deleting all ones must leave the list [3] for exclusion.
The earlier [negative result](../477-mixed/) lies inside that exclusion.

`Conjecture544` records the target for spiders with a branch vertex.
The results here cover subfamilies. The equal-length case has a separate
[Lean proof](../477-rofa/). The gap includes arbitrary multisets of
lengths, small k relative to p, and a single leg longer than 2n.
For n+2 ≤ a < 2n at the excluded arithmetic value, the gap in
`repeated` is exactly depth one of an ordinary leg.

The proof uses the regular-spider alternating blocks also present in
[Alpar Garib's argument](https://github.com/alpargarib/solved-conjectures/blob/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders/PROOF.md)
and the classical path-labeling results of Rosa and
[Cattell](https://doi.org/10.1016/j.disc.2007.03.046), reproved in the
earlier directory. The [previous mixed result](../477-mixed/Unequal.lean)
only prescribed zero along the distinguished leg under a < 2n with a
path exception. A targeted search for zero-rotatable spiders with one
different leg did not identify the exact all-vertices result above.
Rofa's [length-four result](https://arxiv.org/abs/2611.29448)
concerns regular spiders. A targeted search for unequal lengths and
zero-rotatability did not establish priority for the doubled family or
the five-cut obstruction. No priority claim is made.

## Pairing ordinary legs

Reserve the target leg and use the path construction on it. In the
remaining fan, number blocks from one. Pair block u with block 2u
for u = 1, 3, …, 2q−1, where q is the number of doubled legs still
needed. Their tips differ by u times n, exactly the weight of the hub
edge of block u. Delete that edge and join the tips. The resulting leg
traverses block 2u forward and block u backward. Odd and even indices
keep the pairs disjoint. The largest index is 4q−2 for q positive.

`Patterson.tips` in Pairing.lean proves the weight identity.
`Fusion.lean` gives separate vertex and edge maps because reversal moves
the first edge to the join. `Relocate.lean` transports the reserved leg
back to its requested position, including the hub case. For n = 4,
`noCenterSeed` proves the single alpha path cannot put zero at depth
two. The same obstruction occurs for a doubled leg when n = 2.

### Reserving two legs

[Reserve.lean](Reserve.lean) retains the actual alternating blocks after
inserting them around an initial labeled spider. It proves that any t
ordinary legs can be kept together with the differing leg while the
remaining blocks are paired. The initial labels must obey the explicit
range and weight conditions in `Outer`.

For the four-edge midpoint, reserve one eight-edge and one four-edge leg.
Read them as one path from the long tip through the hub. The hub has
index 8 and the target has index 10. The deficit sequence in
[Seeds.lean](Seeds.lean) is 4,3,1,2,3,5,6,4,5,1,0,0,2. The hub deficit
5 satisfies the insertion inequality 6 < 5+4. Lean checks the path
with the existing `Rofa.cert` and proves that the target remains zero.
Two six-edge paths supply the first two positions for n = 2. A simple
three-edge path handles n = 1. Reserving one long and one ordinary leg
leaves p−1 long and k−1 ordinary legs, within the pairing bound.

## What fails for individual joins

[Barrier.lean](Barrier.lean) proves `noSingleCut`. For **every** graceful
labeling of S(4,2,2) with zero at depth four on the long leg, no internal
cut can preserve its weight when the detached piece is reversed and its
tip attached to the hub. The possible incoming edge indices are
2, 3, 4, 6 and 8. The kernel checks a finite implication over labels in
0,…,8, pruning duplicate labels and differences as each vertex is added.

[Exchange.lean](Exchange.lean) proves `exchangeIff` for arbitrary ordered
leg lists of equal sum and a fixed graceful source labeling. Only indices
where the parent changes need attention. The new labeling is graceful
exactly when those indices can be reassigned injectively among themselves
with matching weights. Joining several consecutive pieces in their
original order is a special case. The theorem does not supply a source
labeling or a reassignment for every prescribed zero.

`crossed422` uses hub label 2, long leg 7,1,8,0 and four unit legs
4,5,6,3. Joining 4 to 5 and 6 to 3 changes weights (3,1) to (1,3).
Neither join succeeds alone. This refutes a proposed single-join
induction and gives a successful simultaneous repair on the same target.
It leaves Conjecture 5.4.4 open.

## One differing leg

1. Combine the differing leg and a chosen ordinary leg into one path of
   length L = a+n. Its hub lies at position a. A vertex at depth d on
   the differing leg occurs at a−d, and depth d on the chosen leg at a+d.
   `bridge` checks the edge differences through the reversal.
2. Use a path alpha labeling with an extreme at the chosen position.
   Separate its two classes to leave a consecutive interval for the k−1
   remaining legs. Complement if needed so the hub is on the low side.
   If C is the largest low label and r is the hub label, the required
   first term of an ordinary path permutation is r+n−C−1. It is available
   precisely when C−r < n. `insert` proves this for an arbitrary initial
   configuration satisfying the stated separation and injection hypotheses.
3. If a < n then C ≤ floor(L/2) < n. The sole path exception is the center
   of the four-edge path, here a = 1 and n = 3. `rescue` uses two ordinary
   legs and the short leaf as an explicit initial configuration.
4. If a = n+1 then L = 2n+1 and C = n. The hub must avoid the extreme
   on its side. In deficit coordinates the two zeros are adjacent because
   the edge sums fill 0,…,L−1. A target at distance ≥ 2 from the hub
   therefore works. The earlier mixed argument handles the differing leg
   except for its four-edge midpoint, which is at distance 2.
   For depth one on an ordinary leg, a reversed block puts both zeros
   away from the hub. The exceptional n = 3 has a direct ten-edge initial
   configuration in LongSeed.lean. Unit companions are handled directly.
5. A transposition of equal legs preserves the parent relation. This
   transports the construction to any specified leg. Complement the full
   labeling if the requested vertex received the maximum.

6. For n+2 ≤ a < 2n read the joined path from the ordinary leaf.
   Split after n or n−1 vertices. The hub lies in the second part,
   so its deficit is large enough for insertion. Changing the split
   avoids a forbidden starting value, except that the depth-one target
   needs the first part to contain n vertices.

## Replay and counterexample search

Run `./check.sh` with elan and Lean 4.36.0. It builds from source, runs
leanchecker on all modules, audits the expanded type and axioms, and
rejects a repeated label, a shifted pairing and a missing weight exchange.

Separately, the following finite search checked all 5,588 eligible leg
multisets through 23 edges, totaling 78,251 target representatives.
Equal-length legs are interchangeable. The hub and each depth on one
leg of every distinct length are included.

```bash
set -eo pipefail
g++ -std=c++17 -O3 search.cpp -o /tmp/patterson-search
/tmp/patterson-search 23 emit | python3 verify.py 23
```

For a hub target, the search first tries label swaps with zero fixed.
The fallback assigns differences from largest to smallest. It skips equivalent
untouched legs and rejects duplicate induced differences. The fallback node budget
is per target. The Python checker independently enumerates the required
multisets, reconstructs the edges and verifies both permutations and the
prescribed zero. A timeout or missing witness fails the check. No failure
of search alone would certify a counterexample. The Lean proof uses none
of this finite evidence.
