import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace Atlas426.PDCommon

/-- The ambient group is the CRT product `ZMod 4 × ZMod 9 × ZMod 25`,
written left-associated so that the tiles below are literal Finset products.
It has order `900 = 2^2 * 3^2 * 5^2`. -/
abbrev G := (ZMod 4 × ZMod 9) × ZMod 25

/-- Truncated `p`-adic valuation in `ZMod (p^2)`: `0` for a unit, `1` for a
nonzero multiple of `p`, and `2` for zero. -/
def pval (p : ℕ) {n : ℕ} (x : ZMod n) : ℕ :=
  if x.val = 0 then 2 else if x.val % p = 0 then 1 else 0

/-- `240 * g`, tabulated by the three truncated valuations.  The rational
function `g` below is the common positive-definite complement. -/
def wval : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 10
  | 0, 1, 0 => 8
  | 0, 1, 1 => 12
  | 0, 1, 2 => 12
  | 0, 2, 0 => 8
  | 1, 0, 0 => 10
  | 1, 1, 1 => 45
  | 1, 2, 1 => 60
  | 2, 0, 0 => 10
  | 2, 1, 1 => 45
  | 2, 2, 2 => 240
  | _, _, _ => 0

def w (x : G) : ℕ := wval (pval 2 x.1.1) (pval 3 x.1.2) (pval 5 x.2)

/-- The common pd-tiling complement, as a rational-valued function. -/
def g (x : G) : ℚ := (w x : ℚ) / 240

/-- First tile: digit sets missing levels `(1,1,2)` at `(2,3,5)`. -/
def F0 : Finset G :=
  (({0, 2} : Finset (ZMod 4)) ×ˢ ({0, 3, 6} : Finset (ZMod 9))) ×ˢ
    ({0, 1, 2, 3, 4} : Finset (ZMod 25))

/-- Second tile: digit sets missing levels `(2,2,1)` at `(2,3,5)`.
In fact `F0` and `F1` tile `G` with each other as complement. -/
def F1 : Finset G :=
  (({0, 1} : Finset (ZMod 4)) ×ˢ ({0, 1, 2} : Finset (ZMod 9))) ×ˢ
    ({0, 5, 10, 15, 20} : Finset (ZMod 25))

/-- Exact tiling in convolution-count form: every point has exactly one
representation as a sum from `F` and `D`. -/
def Tiles {H : Type*} [AddGroup H] [DecidableEq H] (F D : Finset H) : Prop :=
  ∀ y : H, ∑ a ∈ F, ∑ d ∈ D, (if a + d = y then 1 else 0 : ℕ) = 1

/-- A positive-definite tiling complement in the sense of
Kiss--Łaba--Marshall--Somlai / Fan--Kiss: nonnegative, normalized at zero,
every Fourier coefficient is a nonnegative real, and convolution with the
tile indicator is identically one.  The Fourier convention here is
`∑ x, g x * χ x`; replacing `χ` by its inverse gives the other convention,
and the quantifier ranges over all characters either way. -/
def PDComplement (F : Finset G) : Prop :=
  (∀ x : G, 0 ≤ g x) ∧ g 0 = 1 ∧
    (∀ χ : AddChar G ℂ, ∃ r : ℝ, 0 ≤ r ∧ ∑ x : G, (g x : ℂ) * χ x = r) ∧
    ∀ x : G, ∑ a ∈ F, g (x - a) = 1

theorem tiles_product {H K : Type*} [AddGroup H] [AddGroup K] [DecidableEq H] [DecidableEq K]
    {A B : Finset H} {C D : Finset K} (hAB : Tiles A B) (hCD : Tiles C D) :
    Tiles (A ×ˢ C) (B ×ˢ D) := by
  intro y
  rw [Finset.sum_product']
  have key : ∀ x ∈ A, ∀ z ∈ C,
      (∑ d ∈ B ×ˢ D, (if (x, z) + d = y then 1 else 0 : ℕ)) =
        (∑ u ∈ B, (if x + u = y.1 then 1 else 0 : ℕ)) *
          ∑ w ∈ D, (if z + w = y.2 then 1 else 0 : ℕ) := by
    intro x _ z _
    rw [Finset.sum_product', Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro w _
    by_cases h1 : x + u = y.1 <;> by_cases h2 : z + w = y.2 <;>
      simp [Prod.ext_iff, h1, h2]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun z hz => key x hx z hz]
  rw [← Finset.sum_mul_sum]
  have h1 : (∑ x ∈ A, ∑ u ∈ B, (if x + u = y.1 then 1 else 0 : ℕ)) = 1 := hAB y.1
  have h2 : (∑ z ∈ C, ∑ w ∈ D, (if z + w = y.2 then 1 else 0 : ℕ)) = 1 := hCD y.2
  rw [h1, h2, mul_one]

theorem tiles_F0_F1 : Tiles F0 F1 := by
  unfold F0 F1
  apply tiles_product _ (by decide : Tiles ({0, 1, 2, 3, 4} : Finset (ZMod 25))
    ({0, 5, 10, 15, 20} : Finset (ZMod 25)))
  apply tiles_product
  · decide
  · decide

theorem tiles_F1_F0 : Tiles F1 F0 := by
  unfold F0 F1
  apply tiles_product _ (by decide : Tiles ({0, 5, 10, 15, 20} : Finset (ZMod 25))
    ({0, 1, 2, 3, 4} : Finset (ZMod 25)))
  apply tiles_product
  · decide
  · decide

theorem card_F0 : F0.card = 30 := by decide

theorem card_F1 : F1.card = 30 := by decide

theorem g_nonneg (x : G) : 0 ≤ g x := by
  unfold g
  positivity

theorem g_zero : g 0 = 1 := by
  have hw : w 0 = 240 := by decide
  unfold g
  rw [hw]
  norm_num

/-- Integer form of the two convolution identities.  This is a finite
kernel check over the `900` points of `G` and the `30` points of each tile;
the independent replay in `replay.py` recomputes it in exact rationals. -/
set_option maxRecDepth 10000 in
theorem w_convolution_F0 : ∀ x : G, ∑ a ∈ F0, w (x - a) = 240 := by
  decide

set_option maxRecDepth 10000 in
theorem w_convolution_F1 : ∀ x : G, ∑ a ∈ F1, w (x - a) = 240 := by
  decide

theorem g_convolution_F0 (x : G) : ∑ a ∈ F0, g (x - a) = 1 := by
  have h := w_convolution_F0 x
  unfold g
  rw [← Finset.sum_div, ← Nat.cast_sum, h]
  norm_num

theorem g_convolution_F1 (x : G) : ∑ a ∈ F1, g (x - a) = 1 := by
  have h := w_convolution_F1 x
  unfold g
  rw [← Finset.sum_div, ← Nat.cast_sum, h]
  norm_num

/-! ### Fourier nonnegativity

For a character of `ZMod (p^2)`, write `t` for its value at `1`.
Its primary order is `p^s` where `s = stype p t ∈ {0,1,2}`.
The character sum over the valuation class `v` is the integer
`stable p s v`. -/

def stype (p : ℕ) (t : ℂ) : ℕ :=
  if t = 1 then 0 else if t ^ p = 1 then 1 else 2

def stable (p s v : ℕ) : ℤ :=
  match s, v with
  | 0, 0 => (p : ℤ) * (p - 1)
  | 0, 1 => (p : ℤ) - 1
  | 0, 2 => 1
  | 1, 0 => -(p : ℤ)
  | 1, 1 => (p : ℤ) - 1
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => -1
  | 2, 2 => 1
  | _, _ => 0

theorem pval_lt (p : ℕ) {n : ℕ} (x : ZMod n) : pval p x < 3 := by
  unfold pval
  split <;> split <;> omega

theorem sum_zmod_val {n : ℕ} [NeZero n] (f : ℕ → ℂ) :
    ∑ x : ZMod n, f x.val = ∑ j ∈ Finset.range n, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (ZMod.finEquiv n).symm (fun x : ZMod n => f x.val)
    (fun i : Fin n => f i.val) (fun x => by simp [ZMod.finEquiv])

/-- Character sum over one truncated-valuation class in `ZMod (p^2)`. -/
theorem coord_sum {p : ℕ} (hp : 1 < p) {t : ℂ} (ht : t ^ (p * p) = 1) (v : ℕ) :
    ∑ x : ZMod (p * p), (if pval p x = v then t ^ x.val else 0) =
      (stable p (stype p t) v : ℂ) := by
  have hp0 : p ≠ 0 := by omega
  have hpp : NeZero (p * p) := ⟨by positivity⟩
  -- Rewrite as a sum over representatives `j < p * p`.
  have hrep : ∀ v : ℕ,
      (∑ x : ZMod (p * p), (if pval p x = v then t ^ x.val else 0)) =
        ∑ j ∈ Finset.range (p * p),
          (if (if j = 0 then 2 else if j % p = 0 then 1 else 0) = v
            then t ^ j else 0) := by
    intro v
    rw [← sum_zmod_val (fun j => if (if j = 0 then 2 else if j % p = 0 then 1 else 0) = v
      then t ^ j else 0)]
    apply Finset.sum_congr rfl
    intro x _
    unfold pval
    rfl
  -- The three class sums, in terms of the total and multiple-of-`p` sums.
  set T : ℂ := ∑ j ∈ Finset.range (p * p), t ^ j with hT
  set M : ℂ := ∑ j ∈ Finset.range p, (t ^ p) ^ j with hM
  have hA2 : (∑ x : ZMod (p * p), (if pval p x = 2 then t ^ x.val else 0)) = 1 := by
    rw [hrep]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      simp only [Finset.mem_range] at hj
      have : ¬((if j = 0 then 2 else if j % p = 0 then 1 else 0) = 2) := by
        split
        · exact absurd ‹j = 0› hj0
        · split <;> omega
      simp [this]
    · simp [hp]
  have hM' : M = ∑ j ∈ Finset.range (p * p), (if j % p = 0 then t ^ j else 0) := by
    rw [hM, ← Finset.sum_filter]
    apply Finset.sum_bij (fun j _ => p * j)
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mul_lt_mul_left p hj, Nat.mul_mod_right p j⟩
    · intro j _ k _ h
      exact Nat.mul_right_cancel (by omega : 0 < p) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjlt, hjmod⟩ := hj
      exact ⟨j / p, by
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hjlt), by
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjmod)]⟩
    · intro j _
      rw [← pow_mul, mul_comm p j, pow_mul]
  have hA1 : (∑ x : ZMod (p * p), (if pval p x = 1 then t ^ x.val else 0)) = M - 1 := by
    have hM1 : M = (∑ x : ZMod (p * p), (if pval p x = 1 then t ^ x.val else 0)) + 1 := by
      rw [hM', hrep]
      have hone : (1 : ℂ) = ∑ j ∈ Finset.range (p * p), (if j = 0 then t ^ j else 0) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          simp [hj0]
        · simp [hp]
      rw [hone, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj0 : j = 0
      · subst hj0; simp [hp0]
      · by_cases hjp : j % p = 0 <;> simp [hj0, hjp]
    rw [hM1]
    ring
  have hA0 : (∑ x : ZMod (p * p), (if pval p x = 0 then t ^ x.val else 0)) = T - M := by
    rw [hrep, hM', hT, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp [hp0]
    · by_cases hjp : j % p = 0 <;> simp [hj0, hjp]
  have hTval : T = if t = 1 then (p * p : ℕ) else 0 := by
    by_cases ht1 : t = 1
    · simp [hT, ht1]
    · rw [if_neg ht1]
      have h := geom_sum_mul t (p * p)
      rw [ht] at h
      have : (∑ j ∈ Finset.range (p * p), t ^ j) * (t - 1) = 0 := by
        rw [h]; simp
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ht1)
  have hMval : M = if t ^ p = 1 then (p : ℕ) else 0 := by
    by_cases htp : t ^ p = 1
    · simp [hM, htp]
    · rw [if_neg htp]
      have h := geom_sum_mul (t ^ p) p
      have hpow : (t ^ p) ^ p = 1 := by rw [← pow_mul, mul_comm p p]; exact ht
      rw [hpow] at h
      have : (∑ j ∈ Finset.range p, (t ^ p) ^ j) * (t ^ p - 1) = 0 := by
        rw [h]; simp
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr htp)
  -- Now split on the primary order and on `v`.
  by_cases ht1 : t = 1
  · have hs : stype p t = 0 := by simp [stype, ht1]
    rw [hs]
    have hTv : T = (p * p : ℕ) := by rw [hTval, if_pos ht1]
    have hMv : M = (p : ℕ) := by
      rw [hMval, if_pos (by rw [ht1]; simp)]
    obtain _ | _ | _ | v := v
    ·
      show (∑ x : ZMod (p * p), (if pval p x = 0 then t ^ x.val else 0)) = _
      rw [hA0, hTv, hMv]
      simp [stable]
      push_cast
      ring
    ·
      show (∑ x : ZMod (p * p), (if pval p x = 1 then t ^ x.val else 0)) = _
      rw [hA1, hMv]
      simp [stable]
      push_cast
      ring
    ·
      show (∑ x : ZMod (p * p), (if pval p x = 2 then t ^ x.val else 0)) = _
      rw [hA2]
      simp [stable]
    ·
      show (∑ x : ZMod (p * p), (if pval p x = v + 3 then t ^ x.val else 0)) = _
      rw [hrep]
      have : ∀ j ∈ Finset.range (p * p),
          (if (if j = 0 then 2 else if j % p = 0 then 1 else 0) = v + 3
            then t ^ j else 0) = 0 := by
        intro j _
        split
        · split <;> omega
        · rfl
      rw [Finset.sum_congr rfl this]
      simp [stable]
  · by_cases htp : t ^ p = 1
    · have hs : stype p t = 1 := by simp [stype, ht1, htp]
      rw [hs]
      have hTv : T = 0 := by rw [hTval, if_neg ht1]
      have hMv : M = (p : ℕ) := by rw [hMval, if_pos htp]
      obtain _ | _ | _ | v := v
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 0 then t ^ x.val else 0)) = _
      rw [hA0, hTv, hMv]
        simp [stable]
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 1 then t ^ x.val else 0)) = _
      rw [hA1, hMv]
        simp [stable]
        push_cast
        ring
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 2 then t ^ x.val else 0)) = _
      rw [hA2]
        simp [stable]
      ·
        show (∑ x : ZMod (p * p), (if pval p x = v + 3 then t ^ x.val else 0)) = _
      rw [hrep]
        have : ∀ j ∈ Finset.range (p * p),
            (if (if j = 0 then 2 else if j % p = 0 then 1 else 0) = v + 3
              then t ^ j else 0) = 0 := by
          intro j _
          split
          · split <;> omega
          · rfl
        rw [Finset.sum_congr rfl this]
        simp [stable]
    · have hs : stype p t = 2 := by simp [stype, ht1, htp]
      rw [hs]
      have hTv : T = 0 := by rw [hTval, if_neg ht1]
      have hMv : M = 0 := by rw [hMval, if_neg htp]
      obtain _ | _ | _ | v := v
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 0 then t ^ x.val else 0)) = _
      rw [hA0, hTv, hMv]
        simp [stable]
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 1 then t ^ x.val else 0)) = _
      rw [hA1, hMv]
        simp [stable]
      ·
        show (∑ x : ZMod (p * p), (if pval p x = 2 then t ^ x.val else 0)) = _
      rw [hA2]
        simp [stable]
      ·
        show (∑ x : ZMod (p * p), (if pval p x = v + 3 then t ^ x.val else 0)) = _
      rw [hrep]
        have : ∀ j ∈ Finset.range (p * p),
            (if (if j = 0 then 2 else if j % p = 0 then 1 else 0) = v + 3
              then t ^ j else 0) = 0 := by
          intro j _
          split
          · split <;> omega
          · rfl
        rw [Finset.sum_congr rfl this]
        simp [stable]

/-- `240` times the Fourier coefficient, tabulated by primary orders
`(s2, s3, s5)`. -/
def r240 : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 7200
  | 0, 1, 1 => 1800
  | 0, 2, 2 => 270
  | 1, 0, 1 => 1200
  | 1, 1, 1 => 1200
  | 1, 2, 0 => 240
  | 1, 2, 1 => 240
  | 1, 2, 2 => 270
  | 2, 0, 2 => 300
  | 2, 1, 2 => 300
  | 2, 2, 2 => 300
  | _, _, _ => 0

/-- Exact integer arithmetic behind the Fourier table: for every primary
order triple, the valuation-class sum equals `r240`. -/
theorem fourier_table : ∀ s1 < 3, ∀ s2 < 3, ∀ s3 < 3,
    (∑ v1 ∈ Finset.range 3, ∑ v2 ∈ Finset.range 3, ∑ v3 ∈ Finset.range 3,
      (wval v1 v2 v3 : ℤ) * stable 2 s1 v1 * stable 3 s2 v2 * stable 5 s3 v3) =
      (r240 s1 s2 s3 : ℤ) := by
  decide

theorem chi_apply (χ : AddChar G ℂ) (x : G) :
    χ x = χ ((1, 0), 0) ^ x.1.1.val * χ ((0, 1), 0) ^ x.1.2.val *
      χ (0, 1) ^ x.2.val := by
  have hx : x = x.1.1.val • ((1, 0), 0 : G) + x.1.2.val • ((0, 1), 0 : G) +
      x.2.val • (0, 1 : G) := by
    ext <;> simp [Prod.ext_iff]
  rw [hx, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]

theorem chi_pow_eq_one (χ : AddChar G ℂ) :
    χ ((1, 0), 0) ^ (2 * 2) = 1 ∧ χ ((0, 1), 0) ^ (3 * 3) = 1 ∧
      χ (0, 1) ^ (5 * 5) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [← AddChar.map_nsmul_eq_pow] <;> simp

theorem stype_lt (p : ℕ) (t : ℂ) : stype p t < 3 := by
  unfold stype
  split <;> split <;> omega

/-- Every Fourier coefficient of `g` is a nonnegative real.  The proof
groups the character sum by truncated valuations in the three primary
coordinates; `coord_sum` evaluates each coordinate class sum and
`fourier_table` is the remaining exact integer arithmetic. -/
theorem g_fourier_nonneg (χ : AddChar G ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ x : G, (g x : ℂ) * χ x = r := by
  set t2 : ℂ := χ ((1, 0), 0) with ht2
  set t3 : ℂ := χ ((0, 1), 0) with ht3
  set t5 : ℂ := χ (0, 1) with ht5
  obtain ⟨hpow2, hpow3, hpow5⟩ := chi_pow_eq_one χ
  -- Double-sum term over valuation triples and points.
  set term : ((ℕ × ℕ) × ℕ) → G → ℂ := fun v x =>
    ((wval v.1.1 v.1.2 v.2 : ℂ) / 240) *
      ((if pval 2 x.1.1 = v.1.1 then t2 ^ x.1.1.val else 0) *
        (if pval 3 x.1.2 = v.1.2 then t3 ^ x.1.2.val else 0) *
        (if pval 5 x.2 = v.2 then t5 ^ x.2.val else 0)) with hterm
  have hpoint : ∀ x : G,
      (∑ v ∈ (Finset.range 3 ×ˢ Finset.range 3) ×ˢ Finset.range 3, term v x) =
        (g x : ℂ) * χ x := by
    intro x
    rw [Finset.sum_eq_single ((pval 2 x.1.1, pval 3 x.1.2), pval 5 x.2)]
    · simp only [hterm]
      rw [if_pos rfl, if_pos rfl, if_pos rfl, chi_apply]
      unfold g w
      push_cast
      ring
    · intro v _ hne
      simp only [hterm]
      have hne' : pval 2 x.1.1 ≠ v.1.1 ∨ pval 3 x.1.2 ≠ v.1.2 ∨
          pval 5 x.2 ≠ v.2 := by
        by_contra h
        push_neg at h
        exact hne (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
      rcases hne' with h | h | h <;> simp [h]
    · simp [pval_lt]
  have hclass : ∀ v : (ℕ × ℕ) × ℕ,
      (∑ x : G, term v x) =
        ((wval v.1.1 v.1.2 v.2 : ℂ) / 240) *
          ((stable 2 (stype 2 t2) v.1.1 : ℂ) *
            (stable 3 (stype 3 t3) v.1.2 : ℂ) *
            (stable 5 (stype 5 t5) v.2 : ℂ)) := by
    intro v
    have e2 : (∑ x : ZMod (2 * 2),
        (if pval 2 x = v.1.1 then t2 ^ x.val else 0)) =
        (stable 2 (stype 2 t2) v.1.1 : ℂ) := coord_sum (by norm_num) hpow2 v.1.1
    have e3 : (∑ x : ZMod (3 * 3),
        (if pval 3 x = v.1.2 then t3 ^ x.val else 0)) =
        (stable 3 (stype 3 t3) v.1.2 : ℂ) := coord_sum (by norm_num) hpow3 v.1.2
    have e5 : (∑ x : ZMod (5 * 5),
        (if pval 5 x = v.2 then t5 ^ x.val else 0)) =
        (stable 5 (stype 5 t5) v.2 : ℂ) := coord_sum (by norm_num) hpow5 v.2
    have hfactor :
        (∑ x : G, term v x) =
          ((wval v.1.1 v.1.2 v.2 : ℂ) / 240) *
            ((∑ x : ZMod 4, (if pval 2 x = v.1.1 then t2 ^ x.val else 0)) *
              (∑ x : ZMod 9, (if pval 3 x = v.1.2 then t3 ^ x.val else 0)) *
              (∑ x : ZMod 25, (if pval 5 x = v.2 then t5 ^ x.val else 0))) := by
      simp only [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
    rw [hfactor, e2, e3, e5]
  refine ⟨(r240 (stype 2 t2) (stype 3 t3) (stype 5 t5) : ℝ) / 240,
    by positivity, ?_⟩
  calc ∑ x : G, (g x : ℂ) * χ x
      = ∑ x : G, ∑ v ∈ (Finset.range 3 ×ˢ Finset.range 3) ×ˢ Finset.range 3,
          term v x := Finset.sum_congr rfl fun x _ => (hpoint x).symm
    _ = ∑ v ∈ (Finset.range 3 ×ˢ Finset.range 3) ×ˢ Finset.range 3,
          ∑ x : G, term v x := Finset.sum_comm
    _ = ∑ v ∈ (Finset.range 3 ×ˢ Finset.range 3) ×ˢ Finset.range 3,
          ((wval v.1.1 v.1.2 v.2 : ℂ) / 240) *
            ((stable 2 (stype 2 t2) v.1.1 : ℂ) *
              (stable 3 (stype 3 t3) v.1.2 : ℂ) *
              (stable 5 (stype 5 t5) v.2 : ℂ)) :=
        Finset.sum_congr rfl fun v _ => hclass v
    _ = ((r240 (stype 2 t2) (stype 3 t3) (stype 5 t5) : ℂ) / 240) := by
        rw [Finset.sum_product', Finset.sum_product']
        have htable := fourier_table (stype 2 t2) (stype_lt 2 t2)
          (stype 3 t3) (stype_lt 3 t3) (stype 5 t5) (stype_lt 5 t5)
        have htableC : (∑ v1 ∈ Finset.range 3, ∑ v2 ∈ Finset.range 3,
            ∑ v3 ∈ Finset.range 3,
              (wval v1 v2 v3 : ℂ) * (stable 2 (stype 2 t2) v1 : ℂ) *
                (stable 3 (stype 3 t3) v2 : ℂ) *
                (stable 5 (stype 5 t5) v3 : ℂ)) =
            (r240 (stype 2 t2) (stype 3 t3) (stype 5 t5) : ℂ) := by
          exact_mod_cast htable
        rw [← htableC, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v1 _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v2 _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v3 _
        ring
    _ = (((r240 (stype 2 t2) (stype 3 t3) (stype 5 t5) : ℝ) / 240 : ℝ) : ℂ) := by
        push_cast
        ring

theorem pdComplement_F0 : PDComplement F0 :=
  ⟨g_nonneg, g_zero, g_fourier_nonneg, g_convolution_F0⟩

theorem pdComplement_F1 : PDComplement F1 :=
  ⟨g_nonneg, g_zero, g_fourier_nonneg, g_convolution_F1⟩

/-! ### No common actual complement -/

theorem card_mul_of_tiles {H : Type*} [AddGroup H] [DecidableEq H] [Fintype H]
    {F D : Finset H} (h : Tiles F D) : F.card * D.card = Fintype.card H := by
  have h1 : ∀ a : H, ∀ d : H, (∑ y : H, (if a + d = y then 1 else 0 : ℕ)) = 1 := by
    intro a d
    rw [Finset.sum_eq_single (a + d)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  calc F.card * D.card
      = ∑ a ∈ F, ∑ d ∈ D, 1 := by
        simp [Finset.sum_const, mul_comm]
    _ = ∑ a ∈ F, ∑ d ∈ D, ∑ y : H, (if a + d = y then 1 else 0 : ℕ) :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ => (h1 a d).symm
    _ = ∑ a ∈ F, ∑ y : H, ∑ d ∈ D, (if a + d = y then 1 else 0 : ℕ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ y : H, ∑ a ∈ F, ∑ d ∈ D, (if a + d = y then 1 else 0 : ℕ) :=
        Finset.sum_comm
    _ = ∑ _y : H, 1 := Finset.sum_congr rfl fun y _ => h y
    _ = Fintype.card H := by simp

theorem sum_mul_sum_of_tiles {F D : Finset G} (h : Tiles F D)
    (φ : G → ℂ) (hφ : ∀ x y : G, φ (x + y) = φ x * φ y) :
    (∑ a ∈ F, φ a) * (∑ d ∈ D, φ d) = ∑ y : G, φ y := by
  rw [Finset.sum_mul_sum]
  calc ∑ a ∈ F, ∑ d ∈ D, φ a * φ d
      = ∑ a ∈ F, ∑ d ∈ D, ∑ y : G, (if a + d = y then φ y else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_eq_single (a + d)]
        · simp [hφ]
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
    _ = ∑ a ∈ F, ∑ y : G, ∑ d ∈ D, (if a + d = y then φ y else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ y : G, ∑ a ∈ F, ∑ d ∈ D, (if a + d = y then φ y else 0) :=
        Finset.sum_comm
    _ = ∑ y : G, φ y := by
        apply Finset.sum_congr rfl
        intro y _
        have hsum : (∑ a ∈ F, ∑ d ∈ D, (if a + d = y then (1 : ℂ) else 0)) = 1 := by
          have hy := h y
          exact_mod_cast hy
        calc ∑ a ∈ F, ∑ d ∈ D, (if a + d = y then φ y else 0)
            = φ y * ∑ a ∈ F, ∑ d ∈ D, (if a + d = y then (1 : ℂ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d _
              by_cases had : a + d = y <;> simp [had]
          _ = φ y := by rw [hsum, mul_one]

/-- Order-two character of the first coordinate. -/
def phi2 (x : G) : ℂ := (-1) ^ x.1.1.val

/-- Order-four character of the first coordinate. -/
def phi4 (x : G) : ℂ := Complex.I ^ x.1.1.val

theorem phi2_add (x y : G) : phi2 (x + y) = phi2 x * phi2 y := by
  have h : ∀ a b : ZMod 4, (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [pow_succ]
  exact h x.1.1 y.1.1

theorem phi4_add (x y : G) : phi4 (x + y) = phi4 x * phi4 y := by
  have h : ∀ a b : ZMod 4,
      Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pow_succ, Complex.I_mul_I] <;> ring
  exact h x.1.1 y.1.1

theorem sum_phi2 : ∑ x : G, phi2 x = 0 := by
  have h4 : (∑ a : ZMod 4, (-1 : ℂ) ^ a.val) = 0 := by
    rw [sum_zmod_val]
    norm_num [Finset.sum_range_succ]
  have : (∑ x : G, phi2 x) = (∑ a : ZMod 4, (-1 : ℂ) ^ a.val) * 225 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [phi2, Finset.sum_const, Finset.card_univ, Finset.mul_sum, mul_comm,
      mul_assoc]
  rw [this, h4, zero_mul]

theorem sum_phi4 : ∑ x : G, phi4 x = 0 := by
  have h4 : (∑ a : ZMod 4, Complex.I ^ a.val) = 0 := by
    rw [sum_zmod_val]
    norm_num [Finset.sum_range_succ, pow_succ, Complex.I_mul_I]
  have : (∑ x : G, phi4 x) = (∑ a : ZMod 4, Complex.I ^ a.val) * 225 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [phi4, Finset.sum_const, Finset.card_univ, Finset.mul_sum, mul_comm,
      mul_assoc]
  rw [this, h4, zero_mul]

theorem sum_F0_phi2 : ∑ a ∈ F0, phi2 a = 30 := by
  have h1 : ∀ a ∈ F0, phi2 a = 1 := by
    intro a ha
    simp only [F0, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha.1.1 with h | h <;> simp [phi2, h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_F0]
  norm_num

theorem sum_F1_phi4 : ∑ a ∈ F1, phi4 a = 15 * (1 + Complex.I) := by
  unfold F1 phi4
  rw [Finset.sum_product', Finset.sum_product']
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  ring

/-- The exact falsifier: `F0` and `F1` each tile `G` (with each other),
share the pd complement `g`, but have no common actual complement.
A common complement `D` would have `|D| = 30`, while the order-two
character (via `F0`) and order-four character (via `F1`) force the four
first-coordinate counts of `D` to be equal, so `4 ∣ |D|`. -/
theorem no_common_complement :
    ¬ ∃ D : Finset G, Tiles F0 D ∧ Tiles F1 D := by
  rintro ⟨D, h0, h1⟩
  have hcard : D.card = 30 := by
    have h := card_mul_of_tiles h0
    rw [card_F0] at h
    have hG : Fintype.card G = 900 := by decide
    rw [hG] at h
    omega
  have hD2 : ∑ d ∈ D, phi2 d = 0 := by
    have h := sum_mul_sum_of_tiles h0 phi2 phi2_add
    rw [sum_F0_phi2, sum_phi2] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hD4 : ∑ d ∈ D, phi4 d = 0 := by
    have h := sum_mul_sum_of_tiles h1 phi4 phi4_add
    rw [sum_F1_phi4, sum_phi4] at h
    exact (mul_eq_zero.mp h).resolve_left (by
      simp [Complex.ext_iff])
  -- First-coordinate counts of `D`.
  set n : ZMod 4 → ℕ := fun j => (D.filter fun d => d.1.1 = j).card with hn
  have hsum : ∀ f : ZMod 4 → ℂ, (∑ d ∈ D, f d.1.1) = ∑ j : ZMod 4, (n j : ℂ) * f j := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := Finset.univ)
      (g := fun d : G => d.1.1) (f := fun d : G => f d.1.1) (by simp)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (g := fun _ => f j) (by
      intro d hd
      simp only [Finset.mem_filter] at hd
      rw [hd.2]), Finset.sum_const, nsmul_eq_mul]
    rfl
  have hexpand : ∀ f : ZMod 4 → ℂ,
      (∑ j : ZMod 4, (n j : ℂ) * f j) =
        (n 0 : ℂ) * f 0 + (n 1 : ℂ) * f 1 + (n 2 : ℂ) * f 2 + (n 3 : ℂ) * f 3 := by
    intro f
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have heq2 : (n 0 : ℂ) - n 1 + n 2 - n 3 = 0 := by
    have h := hD2
    rw [show (∑ d ∈ D, phi2 d) = ∑ d ∈ D, (fun j : ZMod 4 => (-1 : ℂ) ^ j.val) d.1.1 from rfl,
      hsum, hexpand] at h
    norm_num at h
    linear_combination h
  have heq4 : ((n 0 : ℂ) - n 2) + ((n 1 : ℂ) - n 3) * Complex.I = 0 := by
    have h := hD4
    rw [show (∑ d ∈ D, phi4 d) =
        ∑ d ∈ D, (fun j : ZMod 4 => Complex.I ^ j.val) d.1.1 from rfl,
      hsum, hexpand] at h
    norm_num [pow_succ, Complex.I_mul_I] at h
    linear_combination h
  have h02 : n 0 = n 2 := by
    have hre := congrArg Complex.re heq4
    simp at hre
    exact_mod_cast (by linarith : (n 0 : ℝ) = n 2)
  have h13 : n 1 = n 3 := by
    have him := congrArg Complex.im heq4
    simp at him
    exact_mod_cast (by linarith : (n 1 : ℝ) = n 3)
  have h01 : n 0 = n 1 := by
    have hre := congrArg Complex.re heq2
    simp at hre
    rw [h02, h13] at hre
    exact_mod_cast (by linarith : (n 0 : ℝ) = n 1)
  have hcardn : D.card = n 0 + n 1 + n 2 + n 3 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := D) (t := Finset.univ) (f := fun d : G => d.1.1) (by simp)
    rw [h]
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  omega

/-- Main statement.  Compatible pd data does **not** imply an actual
common complement in general: the implication breaks already for two
tiles in the three-prime group `ZMod 4 × ZMod 9 × ZMod 25`. -/
theorem exact_falsifier :
    Tiles F0 F1 ∧ Tiles F1 F0 ∧ PDComplement F0 ∧ PDComplement F1 ∧
      ¬ ∃ D : Finset G, Tiles F0 D ∧ Tiles F1 D :=
  ⟨tiles_F0_F1, tiles_F1_F0, pdComplement_F0, pdComplement_F1,
    no_common_complement⟩

#print axioms exact_falsifier
#print axioms pdComplement_F0
#print axioms pdComplement_F1
#print axioms no_common_complement

end Atlas426.PDCommon
