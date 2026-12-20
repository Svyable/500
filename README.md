# Prescribing zero on spiders with short and doubled legs

Fix n ≥ 1. A spider has p legs of length 2n and k of length n. For **each**
vertex there exists a graceful labeling putting zero there. This holds when
p ≥ 1, p ≤ 4^t and k ≥ p+t. It also holds for equal p and k in the sequence
1, 3, 11, 43, … obtained by multiplying by four and subtracting one.

More strongly, for every t ≥ 0 there is a single k ≥ 1 such that k+t
doubled and k short legs work for **every** positive n. One can take
k₀ = 1 and kₜ₊₁ = 4kₜ+2t−1. The first nontrivial pairs are (4,3),
(15,13), and (58,55). At each step the available block count transforms
by K ↦ 4K+2, so the capacity increases from C(K) to K+1+C(K).

Read [Challenge.lean](Challenge.lean) first. The positive vertex indices
enumerate the edges by their child endpoint. The q+1 vertex labels inject
into 0,…,q. The q absolute differences are positive and distinct, so they
fill 1,…,q. Both bijections follow without an extra hypothesis.

## Proof

Reserve the leg carrying the prescribed vertex. In a fan of K blocks, join
the tips of blocks j and 2j and remove the hub edge of j. The two weights
coincide by the alternating construction. Choose every j strictly above K/4
and at most K/2. Those pairs are disjoint and leave the first quarter free.
Iteration gives C(K) = floor(K/2) − floor(K/4) + C(floor(K/4)), C(0)=0.
Removing two blocks loses at most one pair, which permits the special path
seeds at small lengths. The sufficient test is p ≤ C(2p+k−1).

Each base-four digit costs at most one in K−3C(K). This yields the
logarithmic threshold by integer rounding. For K=3p−1, replacing K by 4K
replaces p by 4p−1 and preserves the sufficient test.

## Provenance and scope

The source proof is [Svyable/500 #256](https://github.com/Svyable/500/pull/256).
This isolated project ports the relevant modules and derives the three claims
from an independently readable definition. See [formalization.yaml](formalization.yaml)
for attribution and [audit](AUDIT.md) for the novelty search.

Run `bash verify.sh` on Linux with the pinned toolchain and bubblewrap.
The script registers NanoDa and con-ron in a temporary configuration for
the bundled Comparator. There are no third-party Lean dependencies.
