# An alternative DRC logarithmic lower bound for Erdős #539

**Scope correction (Dec 23):** Jaime Nistal's earlier [logarithmic-scale theorem](https://conjectures.nist.al/results/erdos539-logarithmic-scale/) proves the substantially stronger lower bound `sqrt(n) exp(sqrt(log n)/64000)` for sufficiently large zero-inclusive n. Public Lean source: [09e61b4](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale). This alternative DRC argument is not a record or a resolution of the exact order.

**Theorem (end-to-end Lean checked; proof-source commit a68bde7 passed hosted CI and independent replay):** For a nonempty set of n positive integers,
let q be the number of distinct values a/gcd(a,b). Then

    n^140 log n ≤ 210000 q^280.

In particular h(n) ≫ sqrt(n)(log n)^(1/280), also under the zero-inclusive
convention (apply the positive result to A minus zero). This refines Kitamura's
qualitative result h(n)/sqrt(n) → ∞; it does not determine the exact
order. The fixed-dimension and arithmetic proof below is a new refinement
of Kenta Kitamura's argument, not a claim of priority for the earlier
negative answers or the power exponent 1/2.

## Book mechanism: multiply the excesses instead of squaring the worst one

Pass to a set F of integer valuation vectors, of size n and positive
difference set D(F) of size q. Ordinary differences are encoded by their
positive and negative parts, so |F−F| ≤ q². This model is classical
(Granville–Roesler, 1999).

For a real coordinate set of dimension d define

    δ_d = 1/(2·11^(d−1)) for d≥1, and δ_0=1/2,
    a_d = 1/2+δ_d.

We prove the explicit fixed-dimensional estimate

    log |D(F)| ≥ a_d log |F| − 2d² log 2.

Translate to include the origin and choose an orthant containing at
least n/2^d points. If every coordinate has the same sign, these points
are recoverable from the differences to/from the origin, which already
pays the bound. Otherwise partition the coordinates into two groups
of sizes l,r>0 with l+r=d, reflecting the negative group.

Use Kitamura's finite dependent-random-choice lemma: for this bipartite
edge set E of e≥n/2^d points, with each part of size at most q, there is
a set U of size ≥ e^k/(2q^(2k−1)) whose pairs have ≥ e/(2q^(1+1/k))
common neighbors. For each positive difference of U, choose a pair
realizing it. The positive differences in its common-neighbor set
give disjoint shadows, indexed by the left-hand difference. Applying
the induction hypotheses *separately* to these two coordinate groups,
with a=a_l and b=a_r, yields

    q^T ≥ c_l c_r 2^(-(a+b)) e^R,
    T=1+(2k−1)a+(1+1/k)b, R=ka+b,
    c_j=2^(-2j²).

Write a=1/2+u, b=1/2+v. Choose k=ceil(2/(u+v)), hence
2≤(u+v)k≤3, k≥2. Direct arithmetic gives

    2R−T = u+v−b/k.
    Write s=u+v, t=sk in [2,3].
    4uv·kT ≤ s²kT
      = t·s(1−a+b)+2a t²+b s²
      ≤ t+2t²+1 ≤ 11(t−1) ≤ 11(t−b)=11k(2R−T).
    Hence R/T−1/2 ≥ 2uv/11.

Here s(1−a+b)=s(1+v−u)≤1, a,b,s≤1, and
2t²+t+1≤11(t−1) is exactly 2(t−2)(t−3)≤0.
The scalar constant 2/11 is sharp at u=v=1/2, k=2 (also k=3).

The crucial inequality is the last bound: δ_(l+r)=2δ_l δ_r/11.
The exponent loss follows the **sum of the two dimensions**, not
twice the worst dimension. The constant loss closes because
R≤T, T≥1, and 2l²+2r²+d+2≤2d² for positive l,r.

## Pass to arbitrary dimension with the proved weak PFR theorem

Put K=q²/n≥1. Apply the weak polynomial Freiman–Ruzsa theorem in the
exact form used by Kitamura (from the teorth/pfr development):
a subset has at least K^(-17)n points and affine rank at most
(40/log 2) log K. Restriction to suitable original coordinates is
injective on this subset and cannot increase the positive-difference
count. Kitamura's adapter uses d≤1+(40/log 2)log K.

For such d, δ_d K^139≥1/2: 11^13≤2^45 and 40·45<139·13 imply 11^(d−1)≤K^139.
If m≥K^(-17)n is the projected cardinality, the fixed-dimension estimate
at m and log q=(log K+log n)/2 imply

    δ_d log n ≤ (35/2)log K + 2d² log 2.

Use 1/2≤log 2≤1, d≤1+80log K, (log K)²≤4K, log K≤K.
The right side is ≤105000 K. Thus log n ≤210000 K^140.
Clear the denominator to get the headline inequality.

## Credits and status

The key new step is the unequal-exponent DRC recursion and its uniform
log-power transfer. The positive-coordinate geometry, finite DRC,
prime-factor bridge, weak PFR theorem and dimension projection are due
to the cited prior work and Kitamura's public formalization. Donor exact
commit 78e0a02a462321e110c182b58e48dbbb8280ad4b, Apache-2.0
(source bundle SHA-256 0755659a6a1965c97cce72cabb385faca7941e5a0292017694d45eb7a6eb704f).
The weak PFR source is rebuilt at teorth/pfr commit 54dc86a9c2eb28daf5b9f7593205cdc12345f27c (Lean 4.36/Mathlib fc4f59e5). The original terminology and source notices are retained in the prepared
donor modules.

* Granville and Roesler, "The Set of Differences of a Given Set",
  American Mathematical Monthly 106 (1999), 338–344.
* Holzman, Lev and Pinchasi, [Projecting Difference Sets on the Positive Orthant](https://doi.org/10.1017/S0963548308009139) (2008), stronger low-dimensional results.
* Fox and Sudakov, [Dependent Random Choice](https://arxiv.org/abs/0909.3271), classical method.
* Schmitt et al., [ProofCouncil](https://arxiv.org/abs/2607.09474), Appendix A.
* [Kenta Kitamura, qualitative disproof of square-root order](https://github.com/KitaKen1/erdos-539-sqrt-disproof/tree/78e0a02a462321e110c182b58e48dbbb8280ad4b).

Initial focused literature and repository searches did not find this
precise logarithmic bound. Priority is unconfirmed. No claim of the
exact order of h(n). The source is AI-assisted under Sven Hardy Benson's
direction. 


## Verification

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All 52 target-reachable official PFR modules rebuilt from source with
fatal warnings; independent `leanchecker PFR.WeakPFR` exit 0.
All six local geometry/bridge/algebra/transfer/final modules compiled
with fatal warnings, independent kernel replay completed. Nine named
quantitative declarations report only `propext`, `Classical.choice`,
and `Quot.sound`. In particular:

* `Erdos539Quantitative.cofactor_log_bound`
* `Erdos539Quantitative.cofactor_power_bound`
* `Erdos539Quantitative.cofactor_log_rate`
* `Erdos539Quantitative.cofactor_zero_inclusive`

No admissions or native_decide. Independent exact-rational controls
(42,680 parameter pairs, 4,950 dimension splits) passed under Python
and Python -O. Deliberately strengthening the scalar coefficient
2/11 to 1/5 is rejected by both exact arithmetic and Lean at u=v=1/2,
k=2. The hosted workflow rebuilds the pinned source chain, including
the two licensed external repositories, rather than consuming trusted
compiled donor artifacts. No exact-head hosted CI claim until green.
