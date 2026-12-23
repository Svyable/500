# Erdős 539: a dimension-free fiber bound and exact small thresholds

For positive integers let Q(A) be the finite set {a/gcd(a,b) : a,b in A} and h(n) the least possible |Q(A)| for |A|=n.

**Theorem (Lean):** h(5)=5 and h(7)=6. In fact |Q(A)|≤q implies |A|≤q for q≤4, and |Q(A)|≤5 implies |A|≤6. Neither result restricts the prime support, exponents or sizes of the numbers. The case h(6)≤6 and ≥5 is not decided by this proof alone.

## The proof spine

Pass to exponent vectors F in the additive group of integer-valued functions, and D(F)={(x-y)^+ : x,y in F}; unique factorization identifies the integer cofactors with these vectors.

Choose a nonconstant coordinate. Let r≥2 be its number of levels in F, q the size of D(F), b the size of the zero-coordinate fiber of D(F), and f_a the size of the F-fiber at level a. Taking differences from the minimum level shows that the projection of D(F) has at least r values. In particular r+b≤q+1. For each positive gap d, at most q+2-r-b shadow vectors project to d.

If a>c, the ordinary difference set F_a-F_c injects into the product of the zero and (a-c) shadow fibers: a difference is determined by its positive and negative parts. Cauchy-Davenport in the torsion-free additive group gives
 f_a+f_c−1 ≤ b(q+2−r−b).
Within each level all shadows belong to the b-element zero fiber.

Thus if smaller shadow counts bound all individual fiber sizes by B, then
 |F|≤r B and 2|F|≤r[b(q+2−r−b)+1].
The second inequality sums the pairwise bound over distinct levels. Strong induction on q and the tiny numerical cases q≤5 complete the result.

Attainment: powers of two for five, and {2,3,4,6,9,12,18} for seven, with cofactor set {1,2,3,4,6,9}.

## Prior art and scope

The positive-orthant reformulation is Granville–Roesler (1999), DOI 10.2307/2589556. The general exponent and separated suspension are in Schmitt et al., [ProofCouncil, Appendix A](https://arxiv.org/abs/2607.09474). Kitamura [proved the ratio to sqrt(n) diverges](https://github.com/KitaKen1/erdos-539-sqrt-disproof). Tiruviluamala's [Palomar record 000005](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000005&version=1) gives the stronger elementary global bound 4n≤(q+1)^2. The July [working report](https://www.erdosproblemaday.com/report/539) proves h(1),...,h(4) and supplies the seven-element witness; its remaining exact gaps include h(5) and h(7). We credit that witness, and do not claim historical priority or an answer to the unrestricted asymptotic question. The new contribution is the fiber inequality and globally exact lower bounds for these sizes. No earlier matching proof found in the initial focused search.

The proofs and exact statement design were prepared with OpenAI Codex assistance under Sven Hardy Benson's direction. Lean v4.36.0, Mathlib fc4f59e577fe, warning-fatal build and independent leanchecker replay locally. No admissions, native computation or custom axioms.
