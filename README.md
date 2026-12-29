# Why dense subsets of the separated suspension still oscillate

[Finite theorem in Lean](Solution.lean) · [Independent question](Challenge.lean) · [Earlier descent](Descent.md)

Write Q(A) for the number of distinct reduced numerators, r(A) for the number of positive quotients, n=|A| and S(A)=(log Q(A)−(log n)/2)/√log n. R(n) uses the minimum Q over all n-point sets. The finite theorem uses the literal zero-inclusive Formal Conjectures definition.

## Finite inequality proved in Lean

Map A into the integer lattice of dimension d with image H. Suppose a single decoder g recovers each difference f(x)−f(y) from x/gcd(x,y), or its negative from y/gcd(x,y), except for differences in Z. Write πᵢ for deletion of coordinate i. Then

    2^d ( |H| − Σᵢ |πᵢ H| ) ≤ 2 Q(A) + |Z|.

Indeed |H−H| ≤ 2Q(A)+|Z|. Nistal's simultaneous compression gives a downset G of equal size with |G+G| ≤ |H−H| and no larger coordinate projections. At most Σᵢ |πᵢ H| points of G have a zero coordinate. Each remaining point v contributes the disjoint block 2v−{0,1}^d to G+G. This proves the inequality.

The second part of Erdos539.thinning incorporates the unrestricted descent. If the inequality gives Q(A) ≥ P > 0, if 81r(A) < n(P²/n)^a with 0 ≤ a < √2−1, and log n ≥ 12000000^8+1, then for some m ≥ n² either S(A)−R(n) or R(n)−R(m) is at least (√2−1−a)/36. This applies even if A is not a minimizer.

## Application on paper to the actual upper family

Take the [variable-width construction](https://github.com/Svyable/500/blob/ff6c511008d8de5a67429be5f0d1838e384b1f5c/VariableWidth.lean). Let t=2^s tend to infinity and log W/t → x > 0 for integer widths W. Put L=log 8. For ANY nonempty subsets of the encoded integer sets retaining fraction ρ with −log ρ/t → β < x, we obtain

    liminf S(A) ≥ (L+x−β)/(4√x),
    limsup log(r(A)/n)/log(Q(A)²/n) ≤ (L+β)/(L+x−β).

For β=0 the score converges to (L+x)/(4√x), so the leading cost of the given construction survives every exp(−o(t)) thinning. This does not establish optimality over unrestricted sets.

### Proof of the application

A leaf has independent bounding-box coordinates u in [0,W²] and v in [0,2W−1], denoting the point (u,W²+v−u) whenever both entries are in [0,W²]. At each internal node with 2j leaves add its level in [0,j²W−1]. The encoding in lattice coordinates is affine in these parameters. The level is directly recorded. Subtract its contributions in each child and recurse to recover all parameter differences from ordinary lattice differences. Hence the parameterization is injective. Shifting to nonnegative coordinates and exponentiating distinct primes preserves both signed differences as quotients and positive differences as numerators.

The bounding box has 3t−1 coordinates of lengths at least W. Its volume V(t) satisfies V(1)=2W(W²+1), V(2j)=j²W V(j)², giving

    V(t) = 8^t W^(4t−1) (1+W^(−2))^t / (4t²).

Only an O(1/W) fraction per leaf is invalid, so the full population is (1−o(1))V(t). Thus n=(1−o(1))ρV(t). Also r(A) ≤ 2^(3t−1)V(t) by counting box differences.

At the root put K=(t/2)²W, V'=V(t/2). Retain the level and all left-child parameters as f, so d=3t/2. Its image H has at least n/V' points. A positive level gap forces all left coordinates of the signed difference positive by separation. The prime exponents of the reduced numerator give the gap and the shifted left differences. Subtract the gap times the separation and use the affine decoder above. Reverse the pair for negative gaps. Zero gaps cost at most 2^(d−1)V' possible differences. Also Σᵢ |πᵢ H| ≤ dKV'/W. Both errors divided by 2^d |H| (after weighting the projection sum by 2^d) are o(1) since d/(Wρ) → 0.

The finite inequality gives Q(A) ≥ (1−o(1)) 2^(d−1)ρKV' ≥ (1−o(1))ρ 8^t W^(2t)/8. The existing variable_bounds lemma gives Q(A) ≤ 8^t W^(2t)/2 by monotonicity. Substitution yields both displayed asymptotic bounds. In particular log n/t² → 4x.

## The depth transition and the unresolved issue

At x=2L, the quotient criterion applies asymptotically whenever

    β < (3−2√2)L ≈ 0.35678.

Indeed (L+β)/(3L−β) < √2−1 precisely in that range. The factor 81 disappears in the limit. If these subsets achieve S(A)−R(n) → 0 along any such sequence, the finite theorem forces nonconvergence. Conversely, if R converges then its limit is at most √L/2 by taking the full family at x=L. The transition lower bound then gives

    liminf (S(A)−R(n)) ≥ ((3−2√2)L−β)/(4√(2L)).

For β=0 this gap is about 0.0437. Even without assuming convergence, taking full families at x=L and x=2L produces different scores, a statement about these families only. The missing step is a matching lower bound for arbitrary sets at transition populations, or a construction that bypasses that cost. The density threshold above is sufficient for the obstruction, with no claim of sharpness.

## Credits and scope

[Schmitt et al., Appendix A](https://arxiv.org/abs/2607.09474v1) for separated suspension, [Jaime Nistal](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale) for compression and the disjoint blocks, and [the earlier arithmetic descent](https://github.com/Svyable/500/tree/d3cd22041692c3247c020a748d72eca0148df4b6) for all inherited modules. See Descent.md for additional attribution. Historical priority unassessed. Run bash ci.sh for the finite statement. The challenge stub is isolated. The negative control changes the base of the dimension factor from 2 to 3.
