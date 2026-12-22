# Erdős #600: quantitative subsequence and deletion estimate

Written consequences in the notation of [README.md](README.md), not Lean-verified. For fixed r≥2, F and H are the maximal edge counts with each edge in 1..r−1 and 1..r triangles respectively, and g=H−F.

## Preserve the Behrend exponent

Use the established tail inequality
[
F(N)/(N(N+1)) \le \sum_{m>N}g(m)/(m(m+1))
]
and the Behrend–Ruzsa–Szemerédi lower bound (F(N)\ge cN^2 e^{-4\sqrt{\log N}}) for large (N). If eventually (g(m)<a m e^{-4\sqrt{\log m}}/\sqrt{\log m}), the tail is at most
[
a\int_N^\infty \frac{e^{-4\sqrt{\log x}}}{x\sqrt{\log x}}\,dx
  = (a/2)e^{-4\sqrt{\log N}}.
]
The integrand is decreasing for (x>1). The lower bound gives at least ((c/2)e^{-4\sqrt{\log N}}) on the left, so any (0<a<c) contradicts the claimed eventual inequality. In particular the displayed lower profile is attained infinitely often, with the same exponential constant as the input.

## One-step growth

From an optimizer on n+1 vertices, uniformly delete one vertex and then remove edges in no surviving triangle. This cleanup is nonrecursive: an edge in a surviving triangle cannot be removed, because each of its two companion edges is in that triangle too. Each old edge is lost on at most three vertex choices: its endpoints, plus its sole witness vertex if it had exactly one incident triangle. Averaging gives (F(n)\ge (1-3/(n+1))F(n+1)), and likewise for H. Isolated-vertex padding gives monotonicity, so each one-step difference is nonnegative and at most (3F(n+1)/(n+1)) or its H analogue. This regularity bound alone does not rule out bounded gaps along a subsequence, and neither result claims the liminf limit.
