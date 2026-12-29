# Erdős #457: native sharp upper coefficient

Held source candidate. No closure claim before exact-head CI and replay.

FC [exact file](https://github.com/google-deepmind/formal-conjectures/blob/b3f74032089e6fd903462c297f4f5ce28d00cfb9/FormalConjectures/ErdosProblems/457.lean) (blob c3849a908ca258430ac1ae48bdca43336dab9fc1), variant `erdos_457.variants.upper`. Exact least-prime q copied from FC under Apache-2.0, native Mathlib carrier. The original conjecture is already solved; the stronger one_sub remains open and is NOT asserted here.

Donor constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451, ForMathlib/NumberTheory/PrimeNumberTheorem/Theorems.lean, Science.PrimeNumberTheorem.theta_div_tendsto_one, is the discovery route. No external source import needed: FC's pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 already has Chebyshev.tendsto_theta_div_atTop and Nat.tendsto_log_primorial_div_atTop in Mathlib.NumberTheory.LSeries.WeakPNT. This corrects the missing-PNT assumption; the proof's sole analytic dependency is native Mathlib.

Proof plan: every prime <q divides the product, so primorial(q−1) divides it. Log of interval product is ≤log n*(log n+log 2). Primorial PNT furnishes A·(q−1)≤log primorial(q−1)+D for A<1. Pick A=(1+ε/2)/(1+ε), absorb O(log n) and D into ε(log n)^2/2, giving the exact coefficient with arbitrary slack, then choose nonnegative vanishing error max(0,q/(log n)^2−1).

A flat finite control detects the false replacement of primorial(q−1) by primorial(q). No external PR/issue/comment or protected branch mutation.
