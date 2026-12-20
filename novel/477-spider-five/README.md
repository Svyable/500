# Five-edge regular spiders are 0-rotatable

> **Prior work and full theorem.** [Alpar Garib](https://github.com/alpargarib/solved-conjectures/tree/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders) previously reported Lean proofs for length five and all lengths above it. See [the all-length formalization](../477-rofa/) for the complete statement and attribution. No priority claim is made here.

For every k ≥ 1 and every prescribed vertex of T(k,5), a graceful labeling
with labels 0 through 5k puts zero at that vertex. The hub is shared by k
otherwise disjoint five-edge paths. This settles the length-five case of
Rofa’s conjecture. All lengths together and the [ProofAtlas December 17
rank 477](https://www.proofatlas.ai/open-problems/) graceful tree conjecture
remain outside this result. Add one to every label for the Atlas convention.

[The length-four paper](https://arxiv.org/abs/2611.29448) states Rofa’s
conjecture and gives the alternating-block, complement, leg-reversal and
two-leg reflection background. We adapted those ideas and searched for
the following two-row pattern. No claim of priority.

## Why just two rows suffice

Write N = 5k. A displayed row starts next to the hub. Complementing every
label x to N−x preserves the weights, so it suffices to put the two
extremes at each of three adjacent pairs of depths.

* **0 and 1.** With hub 0, leg i (counting from zero) reads
  (N−5i, 5i+1, N−5i−1, 5i+2, N−5i−2). The first edges give multiples
  of five. The rest give |N−10i−j| for j from 1 through 4. Opposite
  signs cannot collide because two such j values sum to less than ten.
* **4 and 5.** Use hub 2 and (N−2, 1, N−1, 0, N). The weights are
  N−4 through N in order. Shift the base labeling of the remaining
  k−1 legs up by two, identifying the hubs.
* **2 and 3.** For k ≥ 2 use hub 4 and these rows.

| Leg | Labels | Weights |
| --- | --- | --- |
| First | N−3, 0, N, 1, N−1 | N−7, N−3, N, N−1, N−2 |
| Second | N−5, 3, N−2, 2, N−4 | N−9, N−8, N−5, N−4, N−6 |

The rows use exactly the four lowest and six highest labels and the ten
highest weights. The unused interval including the hub is [4,N−6].
Translate the base spider on k−2 legs into that interval. At k = 2 only
the hub remains. At k = 1 take the path (1,4,0,5,3,2) starting at its hub.
Finally transpose the first leg with the prescribed leg.

## Formal boundary and replay

`SpiderFive.zeroRotatable` in Main.lean quantifies over
`Option (Fin k × Fin 5)`. None is the hub and coordinate d denotes depth
d+1. Each non-hub vertex indexes the edge to its predecessor.
`Graceful` checks both injections, both ranges and hub separation.
The final theorem also proves both surjections by counting.

Run `./check.sh` with elan and Lean 4.36.0. It compiles from source with
warnings fatal, replays each module using leanchecker, checks the final
type and axioms, and requires a corrupted middle pair to fail.
