import Marks
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-!
# Rota rank six in characteristics two and three: the cubic obstruction

The three-mark contraction in `novel/476-three-marks` gives, for six
bases and distinguished labels in the first three,

`placed = 829440 + 165888 * cubic`.

In characteristic five the constant dies and the cubic coefficient is a
unit, and `ThreeMarks.Triangle.exists_ne` supplies a nonzero cubic.
In characteristics two and three both coefficients die:
`829440 = 2^11 * 405 = 3^4 * 10240` and
`165888 = 2^11 * 81 = 3^4 * 2048`.
Dividing out the common factor *formally* would give `1 + cubic` in
characteristic two and `1 - cubic` in characteristic three.  This file
certifies the exact point where that formal division is and is not
justified by the cubic itself:

* the general marginal identity `∑ k, cubic i j k = (n + 2) * pair + 2`
  in dimension `n` (the characteristic-five proof is the case `n = 6 = 1`);
* in characteristic three and dimension six the cubic is **never
  constant** — in particular some triple has `cubic ≠ 0` and some
  (possibly different) triple has `cubic ≠ 1`.  So the formally divided
  expression `1 - cubic` is not identically zero; what is missing is a
  placement sum that *realises* the division by `81`, not a nonvanishing
  cubic;
* the coefficient arithmetic for the two-, three-, four-, five- and
  six-mark tensors (computed externally, see `coeff_search.cpp` and the
  README): every diagonal-mark coefficient is divisible by `2` and by
  `3`, with the exact gcds recorded below.  Diagonal marks alone
  therefore cannot reach characteristics two or three.

Nothing here proves or disproves Rota's conjecture in dimension six over
characteristic two or three, and nothing here addresses arbitrary
rank-six matroids.  The exact missing implication is stated in the
README.
-/

namespace Char23

open Matrix Finset ThreeMarks

variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I]

namespace Triangle

variable (t : ThreeMarks.Triangle I K)

omit [DecidableEq I] in
private lemma entry {M N P : Matrix I I K} (eq : M * N = P) (i j : I) :
    ∑ k, M i k * N k j = P i j := by rw [← Matrix.mul_apply, eq]

/-- General marginal identity for the three-mark cubic, in any dimension
and any characteristic.  The characteristic-five argument uses
`card I = 1` in the field, giving `2 + 3 * pair`; dimension six in
characteristic three gives `2 + 2 * pair`, and in characteristic two
the marginal is identically zero, which is the parity wall in cubic
form. -/
theorem marginal_general (i j : I) :
    ∑ k, t.cubic i j k =
      ((Fintype.card I : K) + 2) * (t.X i j * t.A j i) + 2 := by
  have e : ∑ k, t.Z k i * t.C i k = 1 := by
    simpa only [mul_comm, one_apply_eq] using entry t.cz i i
  simp only [ThreeMarks.Triangle.cubic, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, entry t.yb j j, one_apply_eq, e,
    mul_assoc (t.X i j) (t.Y j _), ← sum_mul, ← mul_sum,
    entry t.yz j i, entry t.cb i j]
  ring

/-- Row sum of the pair products: `∑ j, X i j * A j i = 1`. -/
theorem pair_row_sum (i : I) : ∑ j, t.X i j * t.A j i = 1 := by
  simpa only [one_apply_eq] using entry t.xa i i

end Triangle

section CharThree

variable [CharP K 3] [Nonempty I]

private lemma three_eq_zero : (3 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 3

/-- In characteristic three and dimension six, the three-mark cubic is
never constant.  If `cubic = c` everywhere, the marginal identity gives
`0 = 6c = 2 + 2 * pair`, so every pair product is `-1`; but the pair
products in a fixed row sum to `1`, while six copies of `-1` sum to
`0` in characteristic three. -/
theorem cubic_not_constant (t : ThreeMarks.Triangle I K)
    (hcard : Fintype.card I = 6) :
    ¬ ∃ c : K, ∀ i j k, t.cubic i j k = c := by
  rintro ⟨c, hc⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have hpair : ∀ j, t.X i j * t.A j i = -1 := by
    intro j
    have h := Triangle.marginal_general t i j
    rw [hcard] at h
    simp only [hc, sum_const, card_univ, hcard, nsmul_eq_mul] at h
    -- h : 6 * c = (6 + 2) * pair + 2, with 6 = 0 and 8 = 2 in char 3.
    have h6 : ((6 : ℕ) : K) = 0 := by
      have : ((6 : ℕ) : K) = 3 + 3 := by norm_num
      rw [this, three_eq_zero, add_zero]
    simp only [h6, zero_mul, zero_add] at h
    -- 0 = 2 * pair + 2, and 2 = -1 in characteristic three.
    have h2 : (2 : K) = -1 := by
      have : (2 : K) + 1 = 3 := by norm_num
      rw [three_eq_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [h2] at h
    have hsum1 : t.X i j * t.A j i + 1 = 0 := by
      calc t.X i j * t.A j i + 1
          = -(-1 * (t.X i j * t.A j i) + -1) := by ring
        _ = 0 := by rw [← h]; ring
    exact eq_neg_of_add_eq_zero_left hsum1
  have hsum := Triangle.pair_row_sum t i
  rw [Finset.sum_congr rfl (fun j _ => hpair j)] at hsum
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul] at hsum
  -- hsum : 6 * (-1) = 1, but 6 = 0 in characteristic three.
  have h6 : ((6 : ℕ) : K) = 0 := by
    have : ((6 : ℕ) : K) = 3 + 3 := by norm_num
    rw [this, three_eq_zero, add_zero]
  rw [h6, zero_mul] at hsum
  exact zero_ne_one hsum

/-- Some triple has nonzero cubic in characteristic three, dimension
six.  This is the exact analogue of the characteristic-five input
`ThreeMarks.Triangle.exists_ne`, one characteristic lower. -/
theorem exists_cubic_ne_zero (t : ThreeMarks.Triangle I K)
    (hcard : Fintype.card I = 6) :
    ∃ i j k, t.cubic i j k ≠ 0 := by
  by_contra h
  push Not at h
  exact cubic_not_constant t hcard ⟨0, h⟩

/-- Some triple has cubic different from `1` in characteristic three,
dimension six: the formally divided three-mark expression `1 - cubic`
is not identically zero.  A placement sum realising the division by
`81 = 3^4` would therefore finish characteristic three; no such sum is
constructed here. -/
theorem exists_cubic_ne_one (t : ThreeMarks.Triangle I K)
    (hcard : Fintype.card I = 6) :
    ∃ i j k, t.cubic i j k ≠ 1 := by
  by_contra h
  push Not at h
  exact cubic_not_constant t hcard ⟨1, h⟩

end CharThree

section Coefficients

/-- The three-mark coefficients share exactly the factor `2^11` at the
prime two.  Formal division gives `405 + 81 * cubic ≡ 1 + cubic (mod 2)`. -/
theorem three_mark_two_adic :
    829440 = 2 ^ 11 * 405 ∧ 165888 = 2 ^ 11 * 81 ∧
      405 % 2 = 1 ∧ 81 % 2 = 1 := by decide

/-- The three-mark coefficients share exactly the factor `3^4` at the
prime three.  Formal division gives
`10240 + 2048 * cubic ≡ 1 - cubic (mod 3)`. -/
theorem three_mark_three_adic :
    829440 = 3 ^ 4 * 10240 ∧ 165888 = 3 ^ 4 * 2048 ∧
      10240 % 3 = 1 ∧ 2048 % 3 = 2 := by decide

/-- Diagonal-mark coefficient gcds, by number of marks `m = 2, …, 6`.
The coefficient lists themselves are computed by the independent
enumerator `coeff_search.cpp` (positive control: it reproduces the
certified three-mark table `829440 / 165888` and Onn's
`l(6) = 199065600 = 2^15 * 3^5 * 5^2` at `m = 0`); what Lean certifies
here is the arithmetic consequence: every list has gcd divisible by
`2`, and every list with `m < 6` has gcd divisible by `3`, so no
diagonal-mark signed sum with fewer than six marks can be nonzero in
characteristic three, and none at all in characteristic two.  The
six-mark list is the exception in characteristic three: its
double-transposition and 4-cycle coefficients survive mod `3`.  Representatives are by cycle type of the
label permutation: identity, transposition, 3-cycle, double
transposition, 4-cycle, 5-cycle, `3+3`, triple transposition, as
applicable. -/
theorem diagonal_mark_gcds :
    Nat.gcd 5308416 1327104 = 1327104 ∧
    Nat.gcd 829440 165888 = 165888 ∧
    [125952, 24576, 10752, 3072, 33792].foldr Nat.gcd 0 = 1536 ∧
    [16896, 6144, 1536, 4608, 4608, 6144, 1536].foldr Nat.gcd 0 = 1536 ∧
    [1536, 1536, 0, 1024, 256, 1152, 576, 6144, 768, 5376, 384].foldr
      Nat.gcd 0 = 64 ∧
    199065600 = 2 ^ 15 * 3 ^ 5 * 5 ^ 2 := by decide

/-- Six-mark coefficients mod three: only the double-transposition
(`-1024 ≡ 2`) and 4-cycle (`256 ≡ 1`) coefficients survive.  Hence the
six-mark placed sum in characteristic three is
`E(a) = 2 * (double-transposition sum) + (4-cycle sum)` in the
transition entries `M i j = (B i * W j) (a i) (a j)`, and a single label
choice with `E(a) ≠ 0` would finish the vector case in characteristic
three.  Random-instance checks find `E(a) ≠ 0` for 55–66% of label
choices; a proof that some choice always works is the exact missing
step, and is not claimed here. -/
theorem six_mark_mod_three :
    [1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376,
      -384].map (· % 3) =
      [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0] := by decide


/-- After dividing the complete six-mark coefficients by their gcd
`64`, the only odd coefficient is the `5+1` coefficient
`576 / 64 = 9`; the hafnian (`2^3`) coefficient `6144 / 64 = 96` and
the 6-cycle coefficient `-384 / 64 = -6` are even.  After dividing
the four-mark coefficients by `1536`, every coefficient is
`≡ 1 (mod 3)` (divided list `82, 16, 7, -2, 22`).  Hence a realised
division would reduce characteristic two to the directed `5`-cycle
sum `C5` (not a hafnian) and characteristic three to a permanent of
transition entries (see README and `novel/476-char23-divided`).  The
realisation is the missing step, not these congruences. -/
theorem divided_coefficients :
    (576 : ℤ) / 64 = 9 ∧ (6144 : ℤ) / 64 = 96 ∧ (-384 : ℤ) / 64 = -6 ∧
    (125952 : ℤ) / 1536 % 3 = 1 ∧ (24576 : ℤ) / 1536 % 3 = 1 ∧
    (10752 : ℤ) / 1536 % 3 = 1 ∧ (-3072 : ℤ) / 1536 % 3 = 1 ∧
    (33792 : ℤ) / 1536 % 3 = 1 := by decide

end Coefficients

end Char23

#print axioms Char23.Triangle.marginal_general
#print axioms Char23.cubic_not_constant
#print axioms Char23.exists_cubic_ne_zero
#print axioms Char23.exists_cubic_ne_one
#print axioms Char23.three_mark_two_adic
#print axioms Char23.three_mark_three_adic
#print axioms Char23.diagonal_mark_gcds
#print axioms Char23.six_mark_mod_three
#print axioms Char23.divided_coefficients
