# Prescribing zero on spiders with short and doubled legs

For all positive n, p, k, a spider with p legs of length 2n and k legs of
length n admits a graceful labeling with any chosen vertex labeled zero.
This includes a single short leg and arbitrarily many doubled legs.
The three earlier families are retained as corollaries.

Read [Challenge.lean](Challenge.lean) first. The positive vertex indices
enumerate the edges by their child endpoint. The q+1 vertex labels inject
into 0,…,q. The q absolute differences are positive and distinct, so they
fill 1,…,q. Both bijections follow without an extra hypothesis.

## Proof

Reserve the leg carrying the chosen vertex, or a small path through the
hub in the exceptional seed cases. In the remaining fan let q be the
number of pairs still needed. Pair each odd j in 1,…,2q with the even
block 2q+1−j. Keep that even block attached, reverse j, and join the
tips. The deleted hub edges weigh jn. The new joins weigh |2q+1−2j|n.
These coefficients are precisely the same odd numbers in a new order.
Indeed they lie between 1 and 2q−1, and a collision between distinct
indices would make two odd numbers sum to 2q+1. This works even when
there are no spare blocks. The fusion argument transports vertices and
edges separately, using the new permutation only on the joining edges.

## Provenance and scope

The reflection proof is developed in [Svyable/500 #262](https://github.com/Svyable/500/pull/262), extending #256 and #259.
This isolated project ports the relevant modules and derives all four claims
from an independently readable definition. See [formalization.yaml](formalization.yaml)
for attribution and [audit](AUDIT.md) for the novelty search.

Run `bash verify.sh` on Linux with the pinned toolchain and bubblewrap.
The script registers NanoDa and con-ron in a temporary configuration for
the bundled Comparator. There are no third-party Lean dependencies.
