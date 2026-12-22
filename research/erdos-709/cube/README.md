# Erdős 709 • Every rational exponent above 1/3

[OneThird709.lean](OneThird709.lean) proves **Erdos709.one_third**. For all natural a,b with b positive and b < 3a there is a positive integer L such that for every n,k

    nᵃ ≤ kᵇ  ⇒  Works n (Lk).

Thus for **arbitrary** sets of n distinct integers at least two with maximum M and any natural start s, one can choose distinct multiples in (s, s+LkM]. Taking k = ⌈n^(a/b)⌉ gives the multiplier bound Oε(n^(1/3+ε)) by rational approximation from above. The Lean statement uses integer powers. The constant is large. The exact endpoint and optimal growth remain open here.

## The proof in five steps

Fix a band M/2 < d ≤ M. In a failed Hall test let D be the deficient set, n = |D| and V its union of multiples in (s,s+3kM], so |V| < n. Suppose n ≤ k³. Write F for the number of ordered equalities di = ej with d,e in D and 1 ≤ i,j ≤ 12k. Assume F ≤ Cnk, C ≥ 1, temporarily.

1. **Discard unpopular endpoints.** Mark the first 3k multiples of each d after s. Keep points U in V marked more than H = ⌊k/(4C)⌋ times. Select one (d,t) per distinct dt for 1 ≤ t ≤ k. Cauchy gives at least nk/C such pairs. Start at any of the first k marks u of d. Require u+dt and u+2dt in U. Each discarded endpoint loses at most kH choices per position, since the divisor and t recover the start. At least nk²/(2C) choices survive.
2. **Count collisions of starts.** Two surviving choices at the same u give (d,x,w), using the first divisor and the second pair of endpoints. Then 2x ≡ w modulo d. The endpoints recover u and the second shift. Only the first shift index costs k choices. Residue Cauchy gives (nk²)² ≤ 4C² |V| k E, where E counts (d,x,y) in D × U × U with 2x ≡ 2y modulo d.
3. **Center four rows.** Let Q count x−y = z−w in U. Each quadruple lifts to at least (H+1)⁴ labeled quadruples. For each fixed ordered four divisors, choose one solution and subtract its indices from every solution. This injection removes the start and all four offsets. Each resulting point is a signed product di with |i| ≤ 12k. For any fixed difference, pairs of nonzero indices cost at most 4F by Cauchy. If just one index vanishes, the free divisor and the other index determine the pair once the zero side is chosen. Two zero indices cost n² only at difference zero. Summing squares gives Q(H+1)⁴ ≤ 40000 C n³ k³, including the all-zero cost n⁴ ≤ n³k³.
4. **Recover the missing square root.** Off the diagonal, 2(x−y) is a nonzero signed product with index of magnitude at most 12k. Cauchy gives (E−n|U|)² ≤ 4FQ. Since k ≤ 4C(H+1), this yields E ≤ 6401 C³ n². Substitution gives k³ < 25604 C⁵ n. Hence the reverse weak inequality suffices. Disjoint dyadic windows cost at most 6kM in total.
5. **Discharge the temporary premise.** Reuse the elementary product moments from [PR 333](https://github.com/Svyable/500/pull/333) below. For r = 2^t, n ≤ m^(3r) and k = J² m^(r+8), take p = r(r+8) in the divisor estimate. Then C = 144 Bₚ J m⁴ works on every subset. J = 25604 (144 Bₚ)⁵ suffices. The ratio (r+8)/(3r) tends to 1/3. Rounding m up changes only the constant.

## Attribution and scope

The path argument adapts [Chen and Korsky v2](https://arxiv.org/abs/2607.26450v2) on initial segments. The [problem discussion summarized here](https://erdosproblems.ai/wiki/problems/integer_sequences/E0709) reports a September 2026 claim of the same general exponent attributed to GPT Astra and mentioning GCD sums. [Yi Yu](https://aixiv.online/abs/2612.00861) gives a slope-dependent result. This proof uses an elementary product moment and centering argument. No priority, optimality or independent human review claimed. Developed with OpenAI Codex.

## Verification

From the adjacent vertical project run

    lake exe cache get
    lake --wfail build Solution
    lake env bash -c 'cd ../cube && bash cube-check.sh'

The script checks 17 modules with warnings fatal, replays kernels, audits 23 declarations and tests the band boundary and both strict exponent comparisons. Relaxing the exponent hypothesis breaks this proof. It does not disprove the endpoint.

## Earlier result • Erdős 709 • Every rational exponent above 2/5

**Erdos709.two_fifths** proves, unconditionally, that for natural a,b with b positive and 2b < 5a there is a positive integer L such that

    nᵃ ≤ kᵇ   ⇒   Works n (Lk).

This means every n-element set of integers at least 2, with maximum M, has distinct multiples in every (s,s+LkM] with natural start s. Taking k to be the ceiling of n^(a/b) gives the usual upper bound. The newer theorem above supersedes this bound. The constants from the elementary divisor proof are large. For smaller n, [PR 332](https://github.com/Svyable/500/pull/332) has useful explicit alternatives.

## How the exponent drops

All the steps below are in Lean, including the divisor estimate. First work inside M/2 < d ≤ M. Suppose that matching fails at length 3kM. Use the deficient subset D from the distinct-shift argument below. Put n = |D|, so the union U has size less than n. Let F(K) count the ordered equalities dx = ey for d,e in D and x,y in [1,K].

1. **Two Cauchy counts.** For W the distinct short products and F = F(12k), we have (nk)² ≤ |W| F. For the off-diagonal part A of the doubled residue energy we have A² ≤ 2 |U|³ F. Indeed, after Cauchy on a pair of different points, the two divisors both divide twice their distance. Encode the distance by the two quotients (at most 12k), the first point and a direction bit. These recover both points. The diagonal costs n |U|.
2. **Cancel.** If F ≤ Cnk with C ≥ 1, then nk ≤ C |W| and E² ≤ 6 C k n⁴. Substituting in k |W|² < n E gives k⁵ < 6 C⁵ n². Hence the reverse weak inequality suffices for matching. For an arbitrary maximum, assign the top half its own 3kM block and recurse on the lower half in a disjoint block. The geometric sum costs at most 6kM, with no logarithmic loss.
3. **Control F uniformly.** Gcd709 gives an optional GCD-sum route. The main proof uses a separate elementary argument. Start with the list X = [1,K] and let F(X) count dx = ey with labels x,y in X. Pair two equalities sharing d. Cancelling d gives a new equality with multiplier labels in X × X, valued by their product. The outer labels recover the middle divisor. Cauchy thus gives F(X)² ≤ n F(X × X).
4. **Iterate without bounding M.** For r = 2^t, let Δ bound divisor counts through K^r. Each product of r labels has at most Δ^(r−1) representations by recursive splitting. The terminal equality is determined up to this multiplicity by two divisors and one label. Therefore F(K)^r ≤ n^(r+1) K^r Δ^(r−1). For every fixed p, the elementary prime-factor estimate τ(z)^p ≤ Bₚ z bounds Δ with no dependence on M.
5. **Scale.** For n ≤ m^(5r) and k a suitable constant times m^(2r+6), choose p = r(2r+6). Then Δ is at most a constant times m and one may take C of order m⁶. The constants in TwoFifths709 are chosen to satisfy 6 C⁵ n² ≤ k⁵. Rounding m upward and increasing r proves the statement above for every rational a/b > 2/5.

## Verification and attribution

The midpoint path argument adapts [Chen and Korsky, v2, Lemma 2.1](https://arxiv.org/abs/2607.26450v2). Their published target in Theorem 1.1 uses the initial segment. The [September discussion](https://erdosproblems.ai/wiki/problems/integer_sequences/E0709) reports a proposed stronger general bound via GCD sums. This project makes no priority or optimality claim. The product-moment argument needs no imported analytic estimate. It improves the arbitrary-set exponent checked in this repository.


This project uses the [same matching definitions](../vertical/Hall709.lean) as PR 332. For a finite set A of positive integers at most M and k ≥ 1, consider (s, s+3kM] for any natural start s. The statements also apply when the inputs are all at least two and M is the maximum, as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/41fb62036c6ef73383f2ab65df0fb7d22b9bf81e/FormalConjectures/ErdosProblems/709.lean).

## A necessary condition for failure

Fix D ⊆ A. Let U be the union of the multiples in the window of the members of D. Let W be the set of distinct products dt for d in D and 1 ≤ t ≤ k. Write E for the number of ordered triples (d,x,y) in D × U × U satisfying d | 2(x−y), including the diagonal.

**Erdos709.product_energy** (in namespace Erdos709) proves

    k |W|² ≤ |U| E.

If matching fails, **obstruction** supplies one D with |U| < |D| and k |W|² < |D| E. Consequently **average_cube** gives a matching if k³ ≥ C² R |A| and every deficient D satisfies both |D| k ≤ C |W| and E ≤ R |D|². These are explicit hypotheses. The new argument above restricts the endpoints to popular points.

**Erdos709.separated** proves the matching outright if 2|A| ≤ k³ and every pair of distinct inputs has lcm greater than 6kM. More generally **matching_of_cap** requires H(1+H)|A| ≤ k³ if each positive integer up to 6kM has at most H divisors from A, H ≥ 1.

## Count paths using distinct shifts

Retain any set P of pairs (d,t), with dt taking each value at most B times. Each retained pair gives k marks, the first k multiples of d after s. Cauchy gives at least (k|P|)²/|U| ordered pairs of marks with the same value u when U is nonempty.

For a collision with first divisor d and second shift z, record (d,x,w) = (d,u+z,u+2z). Both new points are in U and 2x ≡ w modulo d. Recover u = 2x−w and z = w−x. The first shift index costs at most k choices and the second retained pair at most B. Both mark indices are then forced. For each d the cross count between residues of 2x and w is bounded by the self count for doubled residues by Cauchy, since doubling can only merge residue classes. Thus **shift_energy** gives

    k |P|² ≤ B |U| E.

Select one representative per distinct product for B=1. This removes one use of a worst-case divisor cap. **matching_of_energy** also allows a different selection and B on each potential obstruction.

## Sharp failure of the pointwise shortcut

For M/2 < d ≤ M and 0 < z ≤ kM, a divisor d of z gives a distinct quotient in [ceil(z/M), 2 ceil(z/M)). Thus at most k such divisors occur. Equality holds for every n ≥ k ≥ 1. Take M=(2k)! (2n+2), z=kM, include z/i for k ≤ i < 2k, and fill the band to n elements. The divisors themselves supply an immediate matching at start zero. Yet z and 2z both occur in U and their difference has k divisors from the input. In particular this defeats a uniform subpolynomial pointwise cap even when n=k³. It leaves a bound restricted to deficient sets possible. See **band_cap** and **sharp_band**.

## Sources and checks

The incidence argument adapts [Chen–Korsky v2, Lemma 2.1](https://arxiv.org/abs/2607.26450v2). The distinct-product selection, explicit constants and sharp band examples are the focus of this implementation. No priority claim. The Hall and Cauchy infrastructure comes from [PR 332](https://github.com/Svyable/500/pull/332). Prepared with OpenAI Codex.

