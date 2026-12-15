# Counting four-coordinate slices

Write μ = |C|(2/3)^n. Fix four coordinates S and choose a forbidden symbol at each coordinate outside S. Keep the words that avoid all these symbols. Count the slice only when projection onto **each** pair of coordinates in S is injective. Let E8 and E9 count such choices with eight and nine surviving words respectively. Each exterior assignment is counted once, using zero as padding on S.

For n ≥ 64, the estimate in `Contact399.plane_bound` is

$$4nμ^2 + 19μ \le 127 + (E_8+9E_9)/3^n.$$

## Proof outline

At a degree-four hole, eight words hit the mask exactly once on its four paired coordinates. Any additional surviving word has at least one hit. If it has two hits, choose contacts at those two positions. Separation forces a third hit. Now choose contacts at the first two positions agreeing at the third. Separation forces the fourth hit. Two such additional words cannot coexist, since they agree on the entire core and the exterior is binary.

At a hole outside the fault set of Transport.lean, distinct contacts cannot agree in two core positions. Such agreement would give a twin, forcing a degree-three alternate mask in the same triple fiber. The eight projections therefore exhaust all symbol pairs except the mask's pair, on every pair of axes. The ninth word, if present, fills all six missing pairs simultaneously.

For a fixed eight-word slice those missing pairs determine the core of the mask uniquely. In a nine-word slice the ninth word determines the core, giving at most nine choices. Summation gives |regular| ≤ E8 + 9E9. Box incidence gives |holes| ≥ (1−μ)3^n. Combine with the fault penalty of Transport.lean.

## Remaining question

It suffices to show E8 + 9E9 ≤ (1−δ)3^n for some absolute δ > 0 in the large-length regime where nμ² is close to 32. The estimate here does not establish that bound. It implies that a sequence approaching 32 must have normalized weighted counts at least 1−o(1). At length four the simplex in Simplex.lean contributes a single nine-word slice.
