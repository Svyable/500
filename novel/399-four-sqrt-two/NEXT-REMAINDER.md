# A fourth-order correction to the finite trifference estimate

Let μ = |C|(2/3)^n for a ternary trifferent code. For n ≥ 768,
the first conclusion subtracts 223/n² from the previous explicit remainder.
The second subtracts 256/n² and adds (184+1/64)·4√2/n^(5/2).
These two bounds are complementary, not a claim that either dominates at every length.

The input is the already established square inequality in FiniteBound.lean.
With x=n, r=4√2, use the nonnegative majorant r(x−4−511/(64x))
for √n times the shifted expression. The 1/x term in its square is
saturated exactly; all further terms in its square are nonnegative.
The two concrete bounds follow by clearing denominators.

The algebraic lemmas were replayed locally under Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, standard axioms.
The code-level endpoints are checked by the existing Lean 4.36.0 workflow
and have their own axiom targets. This proves a finite estimate, not a new
exponential rate, nor the actual optimal next asymptotic coefficient.
The isolated Palomar snapshot and its Comparator targets are unchanged.
