# Patterson 5.4.4 for two leg lengths

[Doubled.lean](Doubled.lean) proves **Patterson.doubled**. For n ≥ 3
with n ≠ 4, p ≥ 1 and k ≥ 2p−1, every vertex of the spider with p legs
of length 2n and k legs of length n can receive zero. Both multiplicities
can grow without bound. For p = k = 1 the same proof gives a path.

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
No claim of mathematical or formalization priority is made.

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
two. This leaves other constructions open.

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
leanchecker on all 20 modules, audits the expanded type and axioms, and
requires both a repeated label and a shifted pairing to fail.

Separately, the following finite search checked all 4,346 eligible leg
multisets through 22 edges, totaling 58,295 target representatives.
Equal-length legs are interchangeable. The hub and each depth on one
leg of every distinct length are included.

```bash
set -eo pipefail
g++ -std=c++17 -O3 search.cpp -o /tmp/patterson-search
/tmp/patterson-search 22 emit | python3 verify.py 22
```

For a hub target, the search first tries label swaps with zero fixed.
The fallback assigns differences from largest to smallest. It skips equivalent
untouched legs and rejects duplicate induced differences. The fallback node budget
is per target. The Python checker independently enumerates the required
multisets, reconstructs the edges and verifies both permutations and the
prescribed zero. A timeout or missing witness fails the check. No failure
of search alone would certify a counterexample. The Lean proof uses none
of this finite evidence.
