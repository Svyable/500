# Corrected modular survivor test for cyclic signed words

**Status:** written proof, independent finite checker and uncompiled Lean
source candidate (Lean 4.36). No kernel verification claimed.

Credit: Victor Logvinovich and Jean-Claude Perez, [Platonic Mirror-Bicone
Prime Architectures, Addendum v2.3, Theorem 2](https://github.com/Dr-Logvinovich/klein-v4-mirror-primes/blob/bf1880225beaeed783a319d158c704a8a99c9edd/platonic_mirror_addendum/platonic_mirror_bicone_addendum_v2_3.tex).
Sven Hardy Benson, AI-assisted independent adaptation. This does not
dispute the authors' permutation-extinction argument, prove a prime
classification, or establish historical priority.

## Exact correction (odd k)

Fix odd k≥3, integer M≥2, and a nontrivial cyclic sign word
ε∈{−1,+1}^k (exclude the all-positive word). Define t₀=1 and
t_{i+1}=ε_{i mod k}t_i. For rotation i the normalized signed sum is
R_i=t_i Σ_{a=0}^k t_{i+a}; normalization is valid since t_i²=1.

If total product is −1, then t_{i+k}=−t_i. The unnormalized window
W_i=Σ_{a=0}^k t_{i+a} is even because k+1 is even; W_k=−W₀ and
W_{i+1}−W_i=−t_{i+1}−t_i∈{−2,0,2}. The discrete intermediate-value
property on even integers yields a zero W_i for 0≤i≤k.
If only endpoint k is chosen, W₀=0 too. Thus one of the actual k rotations
has R_i=0, and it fails modulo every M.

If total product is +1, t is k-periodic; each length-k window has
the same sum T. Hence R_i=1+t_i T. Both signs occur because t₀=1
and a nontrivial word has a negative entry. Therefore all rotations
survive modulo M iff M∤T+1 and M∤1−T.

The positive-total sign words correspond bijectively to interior prefix
vectors (t₁,…,t_{k−1})∈{−1,+1}^{k−1}, with t₀=t_k=1: reconstruct
ε_i=t_i t_{i+1}. If exactly j interior prefixes are negative,
T=k−2j, and there are C(k−1,j) such vectors. j=0 is the excluded all-plus
word. The **modulus-dependent count** is

    S_M(k) = Σ_{j=1}^{k−1} [M ∤ (k−2j+1) and M ∤ (1−k+2j)] C(k−1,j).

Over the integers, or for M>k+1 so there are no nonzero multiples within
the window range, the only two excluded j values have T=±1. Pascal's
identity then recovers the published 2^(k−1)−1−C(k,(k−1)/2) formula.
For smaller moduli it need not hold. No extension of this odd-k count
to even k is asserted here.

## Explicit counterexample to modulus independence

k=7, M=3: j=1,…,6. The formula gives 21 modular survivors, whereas
the exact-zero count is 28. For ε=(−,−,+,+,+,+,+), the interior prefix
count j=1 gives T=5 and rotated normalized sums 6 and −4. Both are
nonzero; 6 is a multiple of 3.

In the actual generalized Fermat setting choose base B=2 and positive
gaps (1,1,2,2,2,2,2). Their minimum 2-adic valuation is 0, so
F₀(2)=3. Exponent prefixes are 0,1,2,4,6,8,10,12 and the actual integer
is 5463=3×1821. This distinguishes a nonzero integer signed sum from
a nonzero residue; it is not a claim about other possible divisors.

## Independent checks and Lean scope

Run `node check.js`. Independently enumerated all 10,914 nontrivial
words for odd k=3,5,…,13 and all resulting modulus pairs M=2,…,23
(132 parameter pairs). Direct rotation sums and the binomial formula
agree exactly; the negative-total zero test, positive-total two-value
test, exact-zero count and binary control also passed. This is finite
computational evidence, not a proof of unbounded k.

`MirrorCyclic.lean` contains generic signed-window parity, translation,
zero crossing, periodic normalized-sum and modular iff candidate
theorems using explicit prefix hypotheses; finite kernel-decision
regressions for k=7, M=3 and M=9, exact-zero count, and binary control.
The unbounded sign-word-to-prefix and binomial count transport are
written above, not claimed Lean-proved. The module requires only the
Lean standard library (no Mathlib). To verify independently, compile
with the pinned Lean toolchain, warning-fatal, print all named axioms
and fresh replay module artifact. No such run yet.

Named audit targets (22):

- `MirrorCyclic.window`
- `MirrorCyclic.window_succ_end`
- `MirrorCyclic.window_step`
- `MirrorCyclic.window_periodic_constant`
- `MirrorCyclic.window_antiperiodic`
- `MirrorCyclic.window_parity`
- `MirrorCyclic.even_path_hits_zero`
- `MirrorCyclic.anti_window_zero`
- `MirrorCyclic.periodic_normalized`
- `MirrorCyclic.periodic_survival_iff`
- `MirrorCyclic.signAt`
- `MirrorCyclic.prefixAt`
- `MirrorCyclic.rotatedSum`
- `MirrorCyclic.survives`
- `MirrorCyclic.survivorCount`
- `MirrorCyclic.survivesExactZero`
- `MirrorCyclic.survivorCountExactZero`
- `MirrorCyclic.seven_mod_three`
- `MirrorCyclic.seven_exact_zero`
- `MirrorCyclic.seven_large_modulus`
- `MirrorCyclic.seven_counterexample`
- `MirrorCyclic.binary_gap_counterexample`
