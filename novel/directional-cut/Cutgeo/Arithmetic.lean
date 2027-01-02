/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

/-!
# A finite mixed-error adapter

Integer target `Y`, dyadic approximant `Z = z / 2^b`, divisible error `G = 2^q g` with
`q ≥ 1`, and a real error `E = Y - Z - G`.

* `below_grid`: if every entry of `E` has absolute value `< 2^{-b}`, then `E = 0` and
  `Z = Y - 2^q g` is an integer matrix congruent to `Y` modulo `2`.
* `adapter`: under that hypothesis, every square minor of `Y` that is nonzero modulo `2`
  is a nonzero minor of `Z`. For a flattening of a product of shared labels this keeps
  the full rank across every cut, so the demands `D(A)` in bits survive exactly.
* Falsifiers at the boundary:
  - `threshold_sharp`: an entry error of exactly `2^{-b}` (here `b = 0`) destroys the minor;
  - `divisible_needs_q`: with `q = 0` the "divisible" error is arbitrary and the minor dies;
  - `frobenius_falsifier`: a Frobenius-relative error `‖E‖_F = ‖Y‖_F / √d` already drops
    the rank of `I_d`, so no exact rank transfer holds under a Frobenius hypothesis.
  - `not_two_adically_small`, `divisible_not_small`: Euclidean and `2`-adic smallness are
    independent.

The first missing implication to an arithmetic tensor lower bound is the tensor-network
flattening bound `rank ≤ ∏ bond dimensions across the cut`, which is not formalized here.
This file proves no lower bound on arithmetic tensor complexity.
-/

open Matrix

namespace Cutgeo.Arith

variable {m n : Type*}

/-- **Below the grid.** An entrywise error smaller than the dyadic grid vanishes. -/
theorem below_grid (b q : ℕ) (Y : Matrix m n ℤ) (z g : Matrix m n ℤ)
    (h : ∀ i j, |((Y i j : ℝ) - (z i j : ℝ) / 2 ^ b - 2 ^ q * (g i j : ℝ))| < 1 / 2 ^ b) :
    ∀ i j, z i j = 2 ^ b * (Y i j - 2 ^ q * g i j) := by
  intro i j
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  set k : ℤ := 2 ^ b * (Y i j - 2 ^ q * g i j) - z i j
  have hk : |(k : ℝ)| < 1 := by
    have hh := h i j
    have : (k : ℝ) = 2 ^ b * ((Y i j : ℝ) - (z i j : ℝ) / 2 ^ b - 2 ^ q * (g i j : ℝ)) := by
      simp only [k]; push_cast; field_simp; ring
    rw [this, abs_mul, abs_of_pos hb]
    calc 2 ^ b * |(Y i j : ℝ) - (z i j : ℝ) / 2 ^ b - 2 ^ q * (g i j : ℝ)|
        < 2 ^ b * (1 / 2 ^ b) := mul_lt_mul_of_pos_left hh hb
      _ = 1 := by field_simp
  have : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hk
    rw [abs_lt] at h1
    omega
  simp only [k] at this
  omega

/-- **Mixed-error adapter.** A square minor of `Y` that is nonzero mod 2 survives as a
nonzero minor of `Z = z / 2^b`. -/
theorem adapter {r : ℕ} (b q : ℕ) (hq : 1 ≤ q) (Y z g : Matrix m n ℤ)
    (h : ∀ i j, |((Y i j : ℝ) - (z i j : ℝ) / 2 ^ b - 2 ^ q * (g i j : ℝ))| < 1 / 2 ^ b)
    (f : Fin r → m) (f' : Fin r → n)
    (hY : ((Y.submatrix f f').map (Int.castRingHom (ZMod 2))).det ≠ 0) :
    ((z.submatrix f f').map (fun x : ℤ => (x : ℚ) / 2 ^ b)).det ≠ 0 := by
  have hz := below_grid b q Y z g h
  set W : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => Y (f i) (f' j) - 2 ^ q * g (f i) (f' j)
  have hZ : (z.submatrix f f').map (fun x : ℤ => (x : ℚ) / 2 ^ b) =
      (Int.castRingHom ℚ).mapMatrix W := by
    ext i j
    simp only [W, RingHom.mapMatrix_apply, map_apply, submatrix_apply, hz, of_apply, eq_intCast]
    push_cast
    field_simp
  have hW2 : (Int.castRingHom (ZMod 2)).mapMatrix W =
      (Y.submatrix f f').map (Int.castRingHom (ZMod 2)) := by
    ext i j
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    simp only [W, RingHom.mapMatrix_apply, map_apply, submatrix_apply, of_apply, map_sub,
      map_mul, map_pow, eq_intCast]
    rw [h2, zero_pow (by omega), zero_mul, sub_zero]
  rw [hZ, ← RingHom.map_det]
  intro h0
  have hdet : W.det = 0 := by simpa using h0
  apply hY
  rw [← hW2, ← RingHom.map_det, hdet, map_zero]

/-! ### Falsifiers -/

/-- At error exactly `2^{-0} = 1` the conclusion fails: `Y = I₁`, `z = 0`, `g = 0`. -/
theorem threshold_sharp :
    (|((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) / 2 ^ 0 - 2 ^ 1 * ((0 : ℤ) : ℝ)| = 1 / 2 ^ 0) ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 2))).det ≠ 0 ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℚ) / 2 ^ 0)).det = 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp
  · simp [det_unique]

/-- With `q = 0` the divisible part is arbitrary: `g = 1` kills the unit minor. -/
theorem divisible_needs_q :
    (∀ i j : Fin 1, |(((1 : Matrix (Fin 1) (Fin 1) ℤ) i j : ℤ) : ℝ) -
        (((0 : Matrix (Fin 1) (Fin 1) ℤ) i j : ℤ) : ℝ) / 2 ^ 0 -
        2 ^ 0 * (((1 : Matrix (Fin 1) (Fin 1) ℤ) i j : ℤ) : ℝ)| < 1 / 2 ^ 0) ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℚ) / 2 ^ 0)).det = 0 := by
  refine ⟨fun i j => ?_, by simp [det_unique]⟩
  fin_cases i; fin_cases j; norm_num

/-- **Frobenius falsifier.** `Z = I_d - e₀₀` (`d ≥ 1`) has determinant zero, while
`‖I_d - Z‖_F² = 1 = ‖I_d‖_F² / d`. -/
theorem frobenius_falsifier (d : ℕ) :
    ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) - Matrix.single 0 0 1).det = 0 ∧
    (∑ i, ∑ j, ((Matrix.single (0 : Fin (d + 1)) (0 : Fin (d + 1)) (1 : ℚ)) i j) ^ 2 = 1) ∧
    (∑ i, ∑ j, ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) i j) ^ 2 = d + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · apply det_eq_zero_of_row_eq_zero 0
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Ne.symm hj]
  · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Ne.symm hi]
    · simp
  · have hrow : ∀ i : Fin (d + 1),
        ∑ j, ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) i j) ^ 2 = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring

/-- A Euclidean-small dyadic error need not be `2`-adically small. -/
theorem not_two_adically_small (b : ℕ) (hb : 1 ≤ b) :
    |(1 : ℚ) / 2 ^ b| ≤ 1 / 2 ∧ padicValRat 2 ((1 : ℚ) / 2 ^ b) = -b := by
  constructor
  · rw [abs_of_pos (by positivity)]
    have : (2 : ℚ) ≤ 2 ^ b := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [one_div, padicValRat.inv, padicValRat.pow,
      show padicValRat 2 2 = 1 from padicValRat.self (p := 2) (by norm_num)]
    ring

/-- Divisibility does not control size: `2^q` is divisible by `2^q` and has size `2^q`. -/
theorem divisible_not_small (q : ℕ) : (2 : ℤ) ^ q ∣ 2 ^ q ∧ |((2 : ℤ) ^ q : ℝ)| = 2 ^ q := by
  refine ⟨dvd_rfl, ?_⟩
  push_cast
  exact abs_of_pos (by positivity)

end Cutgeo.Arith
