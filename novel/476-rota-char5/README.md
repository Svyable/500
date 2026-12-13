# ProofAtlas #476 — Rota basis, rank six, characteristic five

Date: 2026-12-12. Labels: **written** = proof in this file;
**computational** = exact checker replay (`check_char5.py`, ALL PASS;
`--full` replays the order-6 enumeration); **Lean** = core-only Lean
in `RotaChar5.lean`, exit 0, zero sorry, axioms ⊆ {propext, Quot.sound};
**classical** = published theorem cited, not reproved; **CLAIM** =
unrefereed source, not audited and not relied on.
No Palomar / upstream / external action taken.

## Verdict

NOT SOLVED in characteristic 5, but the wall is now much sharper than
"coefficient vanishes":

- **Two-mark identity (written, from the trace formula below).** For
  bases `A_1,…,A_6` in dimension 6 over a field of characteristic 5,
  mark one vector `v_{1,a}` of the first basis in column 1 and one
  vector `v_{2,b}` of the second basis in column 2. The signed sum
  `P_{a,b}` over placements respecting the two marks satisfies

      P_{a,b} = (∏ᵢ det Aᵢ) · (1 − tr(Q₁ᵃ Q₂ᵇ))   in characteristic 5,

  where `Qᵢᵃ = v_{i,a} ⊗ v_{i,a}^*` is the rank-one projection onto
  `v_{i,a}` along the other basis vectors. Hence **if any pair of the
  six bases is not mutually unbiased** — i.e. `tr(Qᵢᵃ Qⱼᵇ) ≠ 1` for
  some `a,b` — **a transversal decomposition exists in characteristic
  5** (nonzero placement sum ⇒ nonzero placement term ⇒ every column
  determinant nonzero; the abstract bridge is Lean-proved).
- **Residual in characteristic 5: pairwise mutually unbiased sextuples**
  (`tr(Qᵢᵃ Qⱼᵇ) = 1` for all `i≠j, a, b`), and within the marked
  method the further rigidity conditions from three, four and five
  marks (§4). No such sextuple is constructed or ruled out here.
- **Characteristic 2, 3 and arbitrary matroids of rank 6: untouched /
  open**, as before. The two-mark coefficient is divisible by 2 and 3,
  so this identity is specific to characteristic 5 (§5).
- **Counterexample search (computational, negative):** 220 structured
  instances over `F₅` (Vandermonde/moment-curve scalings, spikes,
  circulants, weight-3 bases, random) all decompose, decided by an
  exact MRV solver with independently re-verified placements. Random
  sextuples satisfy the two-mark criterion in 50/50 trials.

Screened claims, not relied on: Ercan, arXiv:2612.11136 (dimension
`p` in characteristic `p`; CLAIM, unrefereed — its mechanism needs odd
dimension, see §2), and the rank-five claims screened in the prior
lane (no general rank-5 matroid theorem exists to lift; arbitrary
matroids are settled only through rank 4, classical). The aiXiv
rank-five claim `2612.03914` was not located in search and nothing
here depends on it.

## 1. Why the standard identity is silent in characteristic 5

Onn's identity (classical): for bases `A_1,…,A_n`,

    Σ_{σ∈S_n^n} (∏ᵢ sgn σᵢ) ∏_c det(v_{1,σ₁(c)},…,v_{n,σₙ(c)})
      = c_n ∏ᵢ det Aᵢ,

with `c_n = ELS(n) − OLS(n)` the even-minus-odd Latin-square count.
If `char ∤ c_n` the right side is nonzero, so some placement term is
nonzero: a transversal decomposition. For `n = 6`,

    c₆ = 199065600 = 2^15 · 3^5 · 5^2

(recomputed in the prior lane from the 9408 reduced Latin squares,
sign sum 2304; factorization and vanishing mod 2, 3, 5 are Lean).
So dimension-6 Rota holds in every characteristic except possibly
2, 3, 5, and in characteristic 5 the identity reads `0 = 0`: it
contains no placement information. Any characteristic-5 proof needs
a refined identity whose coefficient does not vanish mod 5.

## 2. The marked contraction and its trace formula

Mark cells `(i,i)`, `i = 1,…,5`, with weights: for functions
`w_i` on the labels of basis `i`,

    P_w = Σ_σ (∏ᵢ sgn σᵢ)(∏_{i≤5} w_i(σᵢ(i))) ∏_c det(column c).

A nonzero `P_w` still forces a transversal placement. Put
`X_i = Σ_a w_i(a) Qᵢᵃ` (so `X_i` ranges over the algebra `T_i` of
operators diagonal in basis `i`; a pure mark `σᵢ(i)=a` is
`X_i = Qᵢᵃ`, no mark is `X_i = I`).

**Factorization (written; tensor argument as in Ercan §2, CLAIM
source, derivation reproduced here).** `P_w = (∏ᵢ det Aᵢ) F(X₁,…,X₅)`
where `F` is the universal contraction: place the alternator
`Ω = Σ_π sgn π · e_{π(1)}⊗…⊗e_{π(6)}` in each row, apply `X_i` to
the factor in position `(i,i)` for `i ≤ 5` (identity in row 6),
take the determinant of each column, multiply. Indeed the row-`i`
alternator in basis `A_i` is `(det A_i)Ω`, and `Qᵢᵃ` in slot `i`
kills exactly the terms with `σᵢ(i) ≠ a` and fixes the rest.
`F` is symmetric multilinear and invariant under simultaneous
conjugation. (Ercan's dimension-`p` theorem is the case `n = p` odd:
exchanging two unmarked rows reverses the sign, forcing
`F = λ∏tr` in characteristic `p`. For `n = 6` even there is no such
collapse; instead we compute `F` exactly.)

**Diagonal values (computational).** For diagonal
`X_i = diag(d_i)`, only Latin placements survive:

    F(diag d₁,…,diag d₅) = Σ_{Latin L} ε(L) ∏_{i≤5} d_i[L_{ii}],

`ε(L)` the product of row and column signs. Symbol permutations
preserve `ε` in even order, so the coefficient of a diagonal mark
tuple depends only on its equality pattern. Exact signed counts
(`tpat.c`, replayed by `check_char5.py --full`):

    pattern      5      4+1    3+2    3+1+1  2+2+1  2+1+1+1  1+1+1+1+1
    t_P          276480 55296  36864  32256  24576  23040    16896
    t_P mod 5    0      1      4      1      1      0        1
    assignments  6      150    300    1200   1800   3600     720

Consistency: `Σ_P assignments(P)·t_P = c₆` (Lean), i.e.
`F(I,I,I,I,I) = c₆ ≡ 0 (mod 5)`, while five of seven patterns are
nonzero mod 5: `F` is not identically zero in characteristic 5.
The all-six-marks table is in the checker/Lean as well
(`5+1` is impossible for a Latin diagonal, coefficient 0).

**Trace formula (written + classical invariant theory).** By the
first fundamental theorem for `GL` (classical), a symmetric
conjugation-invariant multilinear form is a combination of
symmetrized trace monomials indexed by set partitions `Q` of
`{1,…,5}`. Polarization over `ℚ` determines `F` from its diagonal
values; Möbius inversion on the partition lattice turns the table
into block-sum coefficients
`g_Q = 36864, 27648, 12288, −4608, −3072, 6144, 16896` for types
`5, 4+1, 3+2, 2+2+1, 3+1+1, 2+1+1+1, 1^5`, and dividing out the
ordering multiplicities gives integer coefficients:

    F(X₁,…,X₅) = Σ_Q coeff(type Q) ·
        ∏_{blocks B of Q} ( Σ_{cyclic orders of B} tr(∏_{i∈B} X_i) ),

    coeff: 5↦1536, 4+1↦4608, 3+2↦6144, 2+2+1↦−4608,
           3+1+1↦−1536, 2+1+1+1↦6144, 1^5↦16896.

Controls (computational): the same derivation at `n = 4` gives
`F = 8[tr(X₁X₂X₃)+tr(X₁X₃X₂)] + 8∏tr Xᵢ`, verified against the
placement definition on random integer matrices; at `n = 6` the
trace formula agrees with the diagonal Latin formula on random
diagonal inputs, and the expansion formulas of §3–§4 are verified
on random matrices over `F₅`. The invariant-theory step is the one
classical input not reproved here; everything after it is exact
algebra/computation.

## 3. Two marks: the characteristic-5 criterion

Expanding the trace formula with three arguments set to `I`
(`tr I = 6 ≡ 1 mod 5`):

    F(Y, Z, I, I, I) = tr Y · tr Z − tr(YZ)        (mod 5),
    F(Y, I, I, I, I) = 0                          (mod 5, all Y).

The linear vanishing is `c₆/6 ≡ 0 (mod 5)`. With
`Y = Q₁ᵃ`, `Z = Q₂ᵇ` (trace 1 each):

    F(Q₁ᵃ, Q₂ᵇ, I, I, I) = 1 − tr(Q₁ᵃ Q₂ᵇ)       (mod 5).

Row/column relabeling moves the two marks to any two distinct rows
and distinct columns (signs cancel in even order), so:

**Theorem (written).** In dimension 6, characteristic 5, if
`tr(Qᵢᵃ Qⱼᵇ) ≠ 1` for some pair of bases `i≠j` and labels `a,b`,
then a transversal decomposition exists. Equivalently, a
counterexample — or any sextuple the marked method cannot decide
with two marks — must be **pairwise mutually unbiased**:
`tr(Qᵢᵃ Qⱼᵇ) = 1` for all `i≠j, a, b`. (This is the usual MUB
condition with the characteristic-5 normalization `1/6 = 1`.)

Example: coordinate basis vs Fourier basis over `F₂₅`
(`ζ` of order 6, `F_{ka} = ζ^{ka}`, `F⁻¹ = ζ^{-ka}` since `1/6=1`)
is mutually unbiased (checker), so two marks vanish for that pair —
but five marks on the all-Fourier tuple give `t_{4+1}(det F)⁶ ≠ 0`,
so that tuple is decided by more marks. Generic sextuples are
decided by two marks (50/50 random trials, computational).

## 4. Three, four, five marks: the rigidity ladder

Same expansion, `Yᵢ = Qᵢ − I` (trace 0 mod 5), assuming pairwise
mutual unbiasedness so all pair traces `tr(QᵢQⱼ) = 1`:

- **Three marks.**
  `F(Y,Z,W,I,I) = 3[tr Y·tr(ZW) + tr Z·tr(YW) + tr W·tr(YZ)
  + tr(YZW) + tr(YWZ)] (mod 5)`, hence for marks
  `F(Q₁ᵃ,Q₂ᵇ,Q₃ᶜ,I,I) = 3[t₁₂₃ + t₁₃₂ + t₁₂ + t₁₃ + t₂₃]`
  with `t₁₂₃ = tr(Q₁ᵃQ₂ᵇQ₃ᶜ)` etc. Under pairwise MUB this is
  nonzero unless `t₁₂₃ = 1` (using `t₁₂₃·t₁₃₂ = 1` and
  `s + s⁻¹ + 3 = 0 ⟺ s = 1` in characteristic 5, discriminant
  `9 − 4 = 5 = 0`). So three marks decide unless **every triple
  trace is 1**: `tr(QᵢᵃQⱼᵇQₖᶜ) = 1` for all triples and labels.
- **Four marks.** Under pair + triple rigidity, the four-mark value
  is `2(Σ_{cyclic orders} t_{order} + 4) (mod 5)`; it decides
  unless every quadruple cyclic trace sum equals 1.
- **Five marks.** Under the previous rigidities, the five-mark
  value is the cyclic quintuple trace sum corrected by quadruple
  terms (exact formula in checker derivation); vanishing for all
  marks is equivalent to `F` vanishing on the whole product of
  tori `T₁×…×T₅`.

So the marked method in characteristic 5 fails **iff** the five
tori are in the rigid position above. Whether six pairwise mutually
unbiased bases with all triple traces 1 exist in dimension 6 over a
characteristic-5 field — and if so whether they decompose by other
means — is the exact remaining question for this route. (Tensor
products of dimension-2 and dimension-3 MUB triples give pairwise
MUB triples in dimension 6; their triple traces are the first thing
to compute. A full sextuple is reminiscent of the open
four-MUB problem in dimension 6 over `ℂ`, transplanted to
characteristic 5 where the normalization `1/6 = 1` changes the
algebra.)

## 5. Characteristic 2 and 3; matroids

Exact expansion coefficients: `F(Y,Z,I,I,I) = 1327104·(4 trY trZ −
tr(YZ))` over `ℤ`, and the three-mark coefficients are multiples of
`165888`. Both are divisible by 2 and 3, so two/three marks give
nothing in characteristics 2 and 3; the tables show five-mark
coefficients are also all even and divisible by 3
(`t_P ≡ 0 mod 2,3` for every pattern), so the diagonal marked form
vanishes identically there — a different identity is needed, as
before. Arbitrary matroids of rank 6 remain open (rank 5 already
open in general); nothing here touches them.

## 6. Counterexample search (computational)

Exact MRV solver (`mrv.c`: cell choice by fewest feasible labels,
column-rank pruning, sound and exhaustive; placements re-verified
independently in Python): 220 structured `F₅` instances — 60
Vandermonde/moment-curve with per-row coordinate scalings, 40 spikes
`e_j + t·1` (`t = 4` is singular mod 5 since `1 + 6t = 25`, boundary
control), 40 circulants, 40 weight-3 bases, 40 random — all SAT,
max 524377 search nodes. No counterexample; by §3 any
counterexample in characteristic 5 must in particular be pairwise
mutually unbiased, which none of these families is. Falsifier
controls: perturbed coefficient table detected, dependent-column
determinant zero, all-equal-marks coefficient `0 mod 5`.

## 7. Lean core

`RotaChar5.lean` (core-only, toolchain v4.36.0, `-DwarningAsError`,
exit 0, zero sorry, axioms ⊆ {propext, Quot.sound} — see
`axioms.txt` via `check.sh`): `c₆` factorization, vanishing mod
2/3/5, nonvanishing mod primes 7–47, `c₆/6 ≡ 0 (mod 5)`, both
coefficient tables with assignment counts and weighted sums
recovering `c₆`, values mod 5, and the abstract bridge
(nonzero placement sum ⇒ placement with all column determinants
nonzero, over `ℤ` for abstract placements/determinants) with a
zero-weight boundary control. The identification
`P_w = (∏det Aᵢ)F(X₁,…,X₅)` and the trace formula are written/
classical above, **not** formalized; no bridge is faked.

## 8. Residual and next flip

- **Characteristic 5, vector case:** open exactly at pairwise
  mutually unbiased sextuples with triple traces 1 (and higher
  rigidity). Next flip, in leverage order: (1) compute triple traces
  for tensor-product MUB triples and search algebraically for a
  pairwise-MUB sextuple in characteristic 5 — either construct one
  (then test decomposition directly) or prove the rigidity ladder
  contradictory for six bases; (2) if a rigid sextuple exists, a
  non-marked identity (coupled cells / higher-degree ideal
  membership `hdet^m ∈ (vdet_σ)`, `m ≥ 2`) or quotient-to-dimension-5
  argument with the matching/leftover conditions discharged.
- **Characteristic 2, 3:** need an identity whose coefficients are
  not all divisible by 2 resp. 3; marked diagonal forms cannot.
- **Arbitrary matroids rank 6:** open; rank-5 base case itself open.

## Files

- `RotaChar5.lean`, `Axioms.lean`, `lean-toolchain`, `check.sh` —
  Lean core + certification script.
- `check_char5.py` — exact checker (`python3 check_char5.py`,
  also under `-O`; `--full` replays the enumeration).
- `tpat.c` — signed Latin-square diagonal-pattern enumerator.
- `mrv.c` — exact transversal solver for structured search.
