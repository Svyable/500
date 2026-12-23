# How large must the base be?

Here k is the side length, so the game has k² weakly monotone integer piles. Empty piles and ties are allowed. A uniform threshold b means the formula holds in every block B ≥ b at every residue. All bounds refer to the block index.

## A cubic obstruction from a corner exchange

For k ≥ 131 the least threshold b satisfies

    floor((k−3)/2)³ < 64 b
    b ≤ 2(k+1)(k binom(k,2) + floor(k²/4) − 1) + 1.

See Bracket.lean, Piles.threshold_bracket. This leaves a cubic to quartic gap. The proof uses integer arithmetic throughout.

Write j = k−1, t = floor((k−3)/2), q = t+2 and F = floor(t²/16). Set D = qF and E = tF−2. Start with the j by j array D + row − column, read by rows. Its cap is S = jD + binom(j,2). Delete the last t entries of the first t rows. Immediately after the surviving prefix insert the q by q array at base E. Pad with zeroes. The count fits since 4t+4 ≤ 2j+1.

Every new pile is smaller than every old one. The inserted game costs at most tD + binom(t,2). A rising chain using it misses the first t original rows, which frees exactly that much in the row-maxima estimate. A falling chain using it misses all later rows and uses at most j−t original columns at cost at most D+t each. A chain missing it was already capped. These are the crossing constraints proved in Corner.lean and Replace.lean.

The removed corner has mean D−j+t. The total after replacement is

    N = j²D − t²(D−j+t) + q²E
      = kjD + t²(j−t) − (j−2t)D − 2q².

The gain t²(j−t) pays for up to three copies of D plus 2q². Thus N ≥ kjD and S is below N/k + binom(k,2) by at least j. Even the affine part of the proposed answer fails. The proof in Cubic.lean converts this failure into the lower bound on the block index.

## An earlier lower bound from an insertion

Put j = k−1 ≥ 16384, m = floor(sqrt(j)/16), t = floor(sqrt(2j)), h = floor(j/8).
Then every uniform threshold satisfies **b > j m**. This is a lower bound of order k^(3/2). The available upper bound is quartic.

Take the j by j array of values D + row − column in row order, with D = 3jm. Insert a t by t array of the same form at base E = 2jm just after the first h rows. Pad the remaining positions with zeroes. Every inserted value is below every original value. The full cap is still S = jD + j(j−1)/2.

* A chain missing the inserted array is covered by the original grid bound.
* An increasing chain touching the insert skips the first h rows. Its original terms cost at most (j−h)(D+j).
* A decreasing chain touching the insert skips all later rows. Its original terms cost at most j(D+h).
* In either crossing case the inserted terms cost at most tE+t(t−1)/2, which fits the available slack.

The total N = j²D+t²E is at least (j+1)jD because 2t² ≥ 3j. Hence N/k + k(k−1)/2 exceeds S by at least j. The predicted payout is at least this affine quantity. This gives a failure at a block index at least jm.

## Where an upper bound must come from

For N = k²B + r, C = k(k−1)/2 and s = ceil(sqrt r), a beating cap gives kS−N ≤ kC+k(s−1)−r ≤ kC+floor(k²/4)−1. The full-grid proof already excludes words with every chain of length at most k. Centering the area estimate at S/k bounds S by 2k(k+1)(kS−N) in the presence of a longer chain. The remaining quantitative question is how much smaller that cap must be under the integer order constraints.

## Lean entry points

* Defect.lean — Piles.defect_iff, long_scale, peak_defect, defect_window, uniform_lower, uniform_iff.
* Insert.lean — Piles.splice, stair_game, inserted.
* Growth.lean — Piles.threshold_test, growth_parameters, growth.

See .github/workflows/defect.yml for compilation and independent replay. The weighted area inequality follows Tidor, Wang and Yang, Corollary 3.5 (arXiv:1608.04153). This is a finite integer refinement. No claim of priority or of a new continuous constant is made.
