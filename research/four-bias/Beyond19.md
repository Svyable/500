# The next obstruction at nineteen

**Lean theorem.** [FourBias.twenty](Twenty.lean) excludes nineteen. The lower bound is 20 and the upper bound is 27. This extends the earlier Palomar snapshot. All notation follows [Support.md](Support.md).

Suppose N = 19. The support bound gives A = 0 and Z ≤ 2. In the integral Walsh spectrum of 8(1 − 2f) write u for a first- or second-level coefficient, v for a third-level coefficient, and q for a fourth-level coefficient. The exact slack identity in [Equality.lean](Equality.lean) gives

    ∑ u(u+1)/2 + ∑ v(v−1)/2 + ∑_{q ≠ 0} (q−1)(q−2)/2
      = 1 − binom(Z,2).

Every summand is a nonnegative integer. In particular at most one first- or second-level coefficient is outside {−1,0}, and that exception can only be −2 or 1.

## Odd levels vanish

Put O(x) = (g(x) − g(complement x))/2. This is exactly the odd part of the spectrum and takes values 0 and ±8. The first- and third-level sums are −2Z and 2Z. The displayed budget gives

    ∑_{odd} |w| ≤ ∑_{odd} w² ≤ 4Z + 2(1 − binom(Z,2)).

If O is nonzero, the left hand side is at least eight. This forces Z = 2 and all slack terms zero. There are four singleton coefficients −1 and four triple coefficients +1. At a missing antipodal neighbor i, O({i}) = −8. Consequently all four triples contain i and none of the four negative singletons is i.

Choose a negative singleton j. Then O({j}) = 0, since −8 would force all negative singletons to avoid j. The signed sum through j is zero by comparison with O(∅), so exactly one positive triple contains j. Now the second mixed difference of O on i,j at the origin is 4 times the signed sum through both, namely 4. This contradicts divisibility by eight. Therefore O vanishes, the odd coefficients vanish by orthogonality, and Z = 0.

## Eleven odd quartics

No q is negative by the budget. Because every pair is positive, the alternating difference on four variables is q = 4 − 6 + (number of positive triples in the four-set) − f(four-set), so q ≤ 2. Their sum is 27. Hence there are eight doubles and eleven units. Write H for the eleven four-sets with unit coefficient. Every triple is covered evenly by H, by mixed differences as in [Support.lean](Support.lean).

Every coordinate i is covered. For details let P and Q be the signed sums of incident pair and quartic coefficients. Sensitivity gives P + Q = 8. Summing g({j}) − g({i} △ {j}) over all j gives −16 since every distinct pair is positive. The Walsh expression for this sum is 2(5P + Q). Therefore P = −4 and Q = 12. If i were uncovered, parity at each pair through i would force all the corresponding pair coefficients even. At most one can be −2 and the rest must be zero, contradicting P = −4. Moreover the number of edges of H through i is even because Q = 12.

## Two adjacent vertices of degree four

Every vertex has degree at least four, since the three triples through it in one edge need three distinct further edges. The sum of the degrees is 44, so at least five vertices have degree four. Two of those vertices i and j share an edge, since even three disjoint stars of size four would require twelve edges.

The four edges through any degree-four vertex i are i joined to the four faces of a tetrahedron. Indeed, in the link start with abc. The remaining triangles must be abx, acy and bcz with x,y,z outside abc. The pairs ax and bx must be repeated, giving x = y = z. Therefore i has a neighborhood of size five including itself. The three edges through both i and j have union equal to this entire neighborhood. Applying the same statement at j gives the identical five-set. Their two stars together are all five four-subsets of that five-set.

Delete these five edges. They cover every triple evenly, so the six remaining edges still cover every triple evenly. They use at least six vertices, as five vertices support at most five edges. Every used vertex has degree at least four, and the degree sum is 24. Thus exactly six vertices are used, each of degree four. Two adjacent vertices again force a full five-edge boundary. Deleting it leaves a single edge covering its triples once. Contradiction.

[OddGap.lean](OddGap.lean) proves the odd levels vanish. [Rows.lean](Rows.lean) gives the incidence identity and the one-sided bound q ≤ 2. [Eleven.lean](Eleven.lean) proves the deletion argument, and [Twenty.lean](Twenty.lean) combines them. The latter also transfers the lower bound to the response on nine disjoint sensitive blocks by disjoint selector substitution. For the external enumeration excluding 20 through 26, see [Classification.md](Classification.md).
