# A uniform linear saving of nine

For every trifferent ternary code C of length n put μ = |C|(2/3)^n.
The theorem Trifference.uniform_lift in Lift.lean states nμ² + 9μ < 32.
Equivalently μ < 64/(9 + √(81 + 128n)). Compared with the coefficient 5
in Uniform.lean, this improves the explicit all-length bound. The leading
term and the exponential rate are unchanged. Other available estimates
can be stronger for individual lengths or asymptotically.

* Up to length 3 use μ ≤ 2. Through length 22, use the shifted moment
  twice. Starting from u = 2, each update u ← 8/(8−d−c(3/4)^n u) is
  justified by the previous cap and the verified positive denominator.
* At lengths 23 through 41 keep positive projection terms for subset
  sizes 5 through floor(n/3)+1. Bound the entire negative part with the
  pair budget. For M = |C| the resulting inequality is
  A M² + B M ≤ 8·3^n, with A = −76 + Σ binom(n,k)(k−4)/3^k and
  B = (31/4)2^n − Σ binom(n,k)(k−4) over that interval.
  Lean checks the quadratic at the listed integer threshold and proves
  monotonicity above it. It checks the desired inequality one integer below.
  The aggregation and recurrence adapt ShortenedMoment.lean at bf75aee.
* Lengths 42 through 81 use the tilted pair bounds of PairBudget.lean.
  From 82 onward the coarser inequality (n−26)μ² + 24μ ≤ 32 suffices.
  The final comparison reduces to 32·26² < 225n + 3510.

Use bash novel/399-four-sqrt-two/check.sh for replay. This research branch
does not update the isolated registry challenge or assert priority.
