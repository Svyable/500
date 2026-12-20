# Patterson 5.4.4 for one differing leg

[Main.lean](Main.lean) proves **Patterson.oneOutlier**. Take k ≥ 2 legs
of length n ≥ 1 and one leg of positive length a. If a < n or a = n+1,
every vertex can receive zero in a graceful labeling. There is no bound on
k or n. In particular the short leg may be arbitrarily shorter.

The model is [Mixed.ZeroRotatable](../477-mixed/Arbitrary.lean).
The distinguished leg is listed first. All vertices, including every vertex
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
This PR proves the subfamily above. The equal-length case has a separate
[Lean proof](../477-rofa/). The gap includes arbitrary multisets of
lengths and a single longer leg with a ≥ n+2 outside the exclusion.

The proof uses the regular-spider alternating blocks also present in
[Alpar Garib's argument](https://github.com/alpargarib/solved-conjectures/blob/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders/PROOF.md)
and the classical path-labeling results of Rosa and
[Cattell](https://doi.org/10.1016/j.disc.2007.03.046), reproved in the
earlier directory. The [previous mixed result](../477-mixed/Unequal.lean)
only prescribed zero along the distinguished leg under a < 2n with a
path exception. A targeted search for zero-rotatable spiders with one
different leg did not identify the exact all-vertices result above.
No claim of mathematical or formalization priority is made.

## Proof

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

## Replay and counterexample search

Run `./check.sh` with elan and Lean 4.36.0. It builds from source, runs
leanchecker on all 15 modules, audits the expanded type and axioms, and
requires a repeated-label mutation to fail.

Separately, the following finite search checked all 3,357 eligible leg
multisets through 21 edges, totaling 43,077 target representatives.
Equal-length legs are interchangeable. The hub and each depth on one
leg of every distinct length are included.

```bash
set -eo pipefail
g++ -std=c++17 -O3 search.cpp -o /tmp/patterson-search
/tmp/patterson-search 21 emit | python3 verify.py 21
```

The search assigns differences from largest to smallest. It skips equivalent
untouched legs and rejects duplicate induced differences. Its node budget
is per target. The Python checker independently enumerates the required
multisets, reconstructs the edges and verifies both permutations and the
prescribed zero. A timeout or missing witness fails the check. No failure
of search alone would certify a counterexample. The Lean proof uses none
of this finite evidence.
