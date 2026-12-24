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
5. **Discharge the temporary premise.** Reuse the elementary product moments from [PR 333](https://github.com/Svyable/500/pull/333). For r = 2^t, n ≤ m^(3r) and k = J² m^(r+8), take p = r(r+8) in the divisor estimate. Then C = 144 Bₚ J m⁴ works on every subset. J = 25604 (144 Bₚ)⁵ suffices. The ratio (r+8)/(3r) tends to 1/3. Rounding m up changes only the constant.

## Attribution and scope

The path argument adapts [Chen and Korsky v2](https://arxiv.org/abs/2607.26450v2) on initial segments. [Lasu Shin, Distinct multiples in intervals and arithmetic Kakeya, Theorem 1](https://github.com/La5u/erdos-709/blob/1761232efe2d719034192ec4b3cbfb6000850285/paper/erdos709.tex), dated no later than December 7, 2026, proves the same upper-bound scale using GCD estimates. Shin credits a September 14 Samuel Korsky report of a GPT Astra claim of the same exponent without a posted proof ([problem forum](https://www.erdosproblems.com/forum/thread/709)). Shin's [Lean README](https://github.com/La5u/erdos-709/blob/1761232efe2d719034192ec4b3cbfb6000850285/README.md) states that his finite Lean result takes a GCD majorant and does not formalize the asymptotic GCD estimate. The present modular proof discharges the exponent bound unconditionally by a different elementary argument. It is not the first mathematical discovery of the scale. [Yi Yu](https://aixiv.online/abs/2612.00861) gives a slope-dependent result. This proof uses an elementary product moment and centering argument. No priority, optimality or independent human review claimed. Developed with OpenAI Codex.

Clean submission-only continuation of [the original snapshot](https://github.com/Svyable/500/tree/4bf729b456cb142f52abfdc8b59fdc4c063fbdb4), itself a standalone snapshot of [PR 342](https://github.com/Svyable/500/pull/342) at [eecde9c](https://github.com/Svyable/500/tree/eecde9c39768c8aa4bf5499975730087018a25a3/research/erdos-709). Keep this branch separate from main.

    lake exe cache get
    bash check.sh

Challenge.lean is a short independent statement-only module with only Mathlib imports; its one deliberate hole is exactly the theorem selected by comparator-erdos709.json. Solution.lean imports the unchanged modular proof. Palomar's mechanical preflight compares the exact target with the solution and runs its mandatory Lean and con-ron checks, with NanoDa advisory. It does not certify novelty or independent authorship. The script also replays the modules, audits the final axioms and tests that relaxing the strict exponent inequality breaks the proof. This negative test makes no claim about the truth of the endpoint.

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.
