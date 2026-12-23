# Erdős 539: a dimension-free fiber bound and exact small thresholds

For positive integers let Q(A) be the finite set {a/gcd(a,b) : a,b in A} and h(n) the least possible |Q(A)| for |A|=n.

**Theorem (Lean):** the first seven values are 1,2,3,4,5,6,6. Both the positive-integer and the zero-inclusive definitions have exact minimum `min 6 n` for 0≤n≤7. In particular h(5)=5, h(6)=6, h(7)=6. No restriction on prime support, exponents or magnitudes. The main endpoints are `Erdos539Exact.first_seven_positive` and `Erdos539Exact.first_seven`.

## The proof spine

Pass to exponent vectors F in the additive group of integer-valued functions, and D(F)={(x-y)^+ : x,y in F}; unique factorization identifies the integer cofactors with these vectors.

Choose a nonconstant coordinate. Let r≥2 be its number of levels in F, q the size of D(F), b the size of the zero-coordinate fiber of D(F), and f_a the size of the F-fiber at level a. Taking differences from the minimum level shows that the projection of D(F) has at least r values. In particular r+b≤q+1. For each positive gap d, at most q+2-r-b shadow vectors project to d.

If a>c, the ordinary difference set F_a-F_c injects into the product of the zero and (a-c) shadow fibers: a difference is determined by its positive and negative parts. Cauchy-Davenport in the torsion-free additive group gives
 f_a+f_c−1 ≤ b(q+2−r−b).
Within each level all shadows belong to the b-element zero fiber.

Thus if smaller shadow counts bound all individual fiber sizes by B, then
 |F|≤r B and 2|F|≤r[b(q+2−r−b)+1].
The second inequality sums the pairwise bound over distinct levels. Strong induction on q and the tiny numerical cases q≤5 prove h(5) and h(7). The remaining six-point case is settled by the certificate below.

Attainment: powers of two for one through six, and {2,3,4,6,9,12,18} for seven, with cofactor set {1,2,3,4,6,9}.

## Prior art and scope

The positive-orthant reformulation is Granville–Roesler (1999), DOI 10.2307/2589556. The general exponent and separated suspension are in Schmitt et al., [ProofCouncil, Appendix A](https://arxiv.org/abs/2607.09474). Kitamura [proved the ratio to sqrt(n) diverges](https://github.com/KitaKen1/erdos-539-sqrt-disproof). Tiruviluamala's [Palomar record 000005](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000005&version=1) gives the stronger elementary global bound 4n≤(q+1)^2. The July [working report](https://www.erdosproblemaday.com/report/539) proves h(1),...,h(4) and supplies the seven-element witness; its remaining exact gaps include h(5) and h(7). We credit that witness, and do not claim historical priority or an answer to the unrestricted asymptotic question. The new contribution is the fiber inequality and globally exact lower bounds for five, six and seven. No earlier matching proof found in the initial focused search.

The proofs and exact statement design were prepared with OpenAI Codex assistance under Sven Hardy Benson's direction. Lean v4.36.0, Mathlib fc4f59e577fe, warning-fatal build and independent leanchecker replay locally. No admissions, native computation or custom axioms.

## The six-point finite quotient (not a bounded search over integers)

Suppose there are six distinct positive integers and only five cofactors. Order both sets. Any pair of integer indices has a label in Fin 5, determined by its reduced cofactor; reversing the pair gives the opposite cofactor. Numeric order forces label(i,j)>label(j,i) for i>j. Label zero is the cofactor one.

Choose one prime coordinate witnessing each of the four nonunit labels. In each selected coordinate rank the distinct valuation values of all five labels, from zero upwards. This yields four rank tables, each with entries in Fin 5. The ordered-pair rank table is linked to the global labels. The rank inequalities preserve zero, strict order, and equality; positive parts of differences satisfy:
- opposite directions cannot both be positive;
- nonpositive directions are transitive;
- consecutive strict rises force the long difference strictly above both short differences;
- tied points have identical differences to and from any third point.
Each nonunit label has a positive rank in its own witnessing coordinate.

The abstract Model contains exactly these constraints (a relaxation of actual arithmetic, so UNSAT is sufficient). The formula has 836 variables and 21,293 clauses; its 8,505-addition trimmed LRAT refutation is reconstructed from the compressed source. All additions are RUP. `RankCNF539.satisfies` proves the abstract model satisfies the generated CNF, clause by clause; `Model539.actual_model` constructs the model from actual integer cofactors, including the four witnesses. `Cert539` uses Mathlib's Mario Carneiro FromLRAT to build a kernel proof (only propext). `Close539Fast.exact_formula` computes the exact equality of the generated formula and the raw certificate formula using decide +kernel; no native oracle or trusted solver. `Exact539` composes the endpoints and handles zero-inclusive sets by removing zero (the new cofactor zero is distinct from positive cofactors).

The independent Python generator yields the same bytes as Lean. The independent Python RUP verifier passes normally and with -O; deleting the last refutation hints is rejected. Corrupting the first kernel proof line also fails with 'no refutation'. All six Lean modules pass independent leanchecker, warning-fatal builds, and 14 named standard-axiom audits. The external mathematical priority review and exact-head hosted CI remain separate. The six-point proof is a finite proof over the abstract rank quotient, not a handwritten Book argument.

## Eight-point sequel
The new dimension-free structural theorem gives **h(8)=7**, with the same minima for positive and zero-inclusive conventions. See [the Book proof](EIGHT-BOOK.md), with binary balanced rectangles and the square-class obstruction. This adds three exact public endpoints without invoking any SAT certificate.
