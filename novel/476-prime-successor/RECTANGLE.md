# A quadratic veto bound for all flat transitions

Let p ≥ 5 be prime and n = p+1. Over any field of characteristic p, take invertible first and second row matrices A and B. Put C = BA⁻¹ and Y = C⁻¹. Assume C(x,i)Y(i,x) = 1 for every label x and slot i. With the first row fixed, **at least n²/4 distinct second permutations** have nonzero signed completion score. One can veto any fewer than n²/4 entire permutations before choosing the second row and still win online. The earlier 4(n−2) bound remains available where stronger. In dimension four the separate five-veto result applies even without flatness.

## Proof for review

Write S for the support, R(x,y,i,j) for the cross ratio and W,M for the two counts in RawMoment. When W ≠ −2M the balanced pair estimate gives n(n−1)/2. When W = −2M and every ratio is a sign, the cubic estimate gives n³/16. Both suffice.

Otherwise take R(x,y,j,k) outside {1,−1}, still with W = −2M. For each of the four corners i ∈ {j,k}, u ∈ {x,y}, form

    E(i,u) = { (r(i), r⁻¹(u)) | r ∈ S }.

A missing pair (z,t) forces R(z,u,i,t) to be a sign by the two-position formula. Indeed the mask prescribing r(i)=z and r(t)=u vanishes. Its value after multiplying by two is a nonzero scalar times the difference of a ratio and its reciprocal. Coincident indices give ratio one directly.

If (z,t) misses all four images, divide R(z,y,i,t) by R(z,x,i,t) for each i. Both R(x,y,j,t) and R(x,y,k,t) are signs. Their quotient is R(x,y,j,k), a contradiction. Consequently n² ≤ 4|S|. The online transport is the established veto_from_score_bound.

The inverse in the second coordinate is essential. No independence of the four images or uniform distribution of the scores is assumed. The field, flatness, and second-round hypotheses remain. The argument does not treat arbitrary nonflat transitions or establish optimality.

## Verification and priority

AI-assisted proof. Parent 2d7052f. Run bash novel/476-prime-successor/check.sh for the Lean, axiom and exported-term checks. In particular review rectangle_scores and the normalization in flat_quadratic_veto. Independent mathematical review and historical priority remain open.
