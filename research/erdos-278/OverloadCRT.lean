/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadExact
import CapacityCRT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Finset Erdos278.CapacityCRT
namespace Erdos278.Overload

variable {p n : ℕ}
abbrev Labels (p : ℕ) := Fin (p+2)

def dim (p : ℕ) (m : Fin n → ℕ) : Option (Fin n) → ℕ
  | none => p
  | some i => m i

def commonPeriod (p : ℕ) (m : Fin n → ℕ) : ℕ :=
  ∏ k : Option (Fin n), dim p m k

theorem commonPeriod_eq (p : ℕ) (m : Fin n → ℕ) :
    commonPeriod p m = p * ∏ i, m i := by
  simp [commonPeriod,Fintype.prod_option,dim]

theorem dim_pos (hp : 0 < p) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    ∀ k, 0 < dim p m k := by
  intro k
  cases k with
  | none => exact hp
  | some i => exact hm i

theorem dim_coprime (m : Fin n → ℕ) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    ∀ i j, i ≠ j → (dim p m i).Coprime (dim p m j) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact hroot j
  | some i =>
    cases j with
    | none => exact (hroot i).symm
    | some j => exact hpair i j (fun h => hij (congrArg some h))

def splitDim (p : ℕ) (m : Fin n → ℕ) :
    (∀ k : Option (Fin n), Fin (dim p m k)) ≃
      Fin p × (∀ i : Fin n, Fin (m i)) where
  toFun x := ⟨x none,fun i => x (some i)⟩
  invFun z k := match k with
    | none => z.1
    | some i => z.2 i
  left_inv x := by funext k; cases k <;> rfl
  right_inv z := by cases z; rfl

noncomputable def commonCRT (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    Fin (commonPeriod p m) ≃ Fin p × (∀ i : Fin n, Fin (m i)) :=
  (crtEquiv (dim p m) (dim_pos hp m hm) (dim_coprime m hroot hpair)).trans
    (splitDim p m)

theorem commonCRT_modEq (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (x r : Fin (commonPeriod p m)) (i : Fin n) :
    x.val % (p*m i) = r.val % (p*m i) ↔
      (commonCRT hp m hm hroot hpair x).1 = (commonCRT hp m hm hroot hpair r).1 ∧
      (commonCRT hp m hm hroot hpair x).2 i = (commonCRT hp m hm hroot hpair r).2 i := by
  change x.val ≡ r.val [MOD p*m i] ↔ _
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (hroot i)]
  simp only [Fin.ext_iff]
  rfl

def weights (m : Fin n → ℕ) (i : Fin n) : ℚ := 1/(m i : ℚ)

theorem weight_range (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    ∀ i, 0 ≤ weights m i ∧ weights m i ≤ 1 := by
  intro i
  have hv : (1:ℚ) ≤ m i := by exact_mod_cast hm i
  unfold weights
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hv⟩

noncomputable def integerDensity (p : ℕ) (m : Fin n → ℕ)
    (r : Fin n → Fin (commonPeriod p m)) : ℚ := by
  classical
  exact (∑ x : Fin (commonPeriod p m), if ∃ i, x.val % (p*m i) =
    (r i).val % (p*m i) then (1:ℚ) else 0) / commonPeriod p m

/-- Exact normalized miss count in one residue fiber, no independence assumption
beyond the literal distinct product coordinates. -/
theorem fiber_miss_count (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (f : Fin n → Fin p) (r : ∀ i : Fin n, Fin (m i)) (y : Fin p) :
    (∑ t : (∀ i : Fin n, Fin (m i)),
      if ¬ ∃ i, f i = y ∧ t i = r i then (1:ℚ) else 0) =
    (∏ i, (m i : ℚ)) * ∏ i ∈ fiber f y, (1 - weights m i) := by
  classical
  let g (i : Fin n) (v : Fin (m i)) : ℚ := if f i = y ∧ v = r i then 0 else 1
  have hpoint (t : ∀ i : Fin n, Fin (m i)) :
      (if ¬ ∃ i, f i = y ∧ t i = r i then (1:ℚ) else 0) = ∏ i, g i (t i) := by
    by_cases h : ∃ i, f i = y ∧ t i = r i
    · rw [ite_eq_right (not_not.mpr h)]
      obtain ⟨i,hi⟩ := h
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [g,hi]
    · rw [ite_eq_left h]
      have h1 (i : Fin n) : g i (t i) = 1 := by
        apply ite_eq_right
        exact fun hi => h ⟨i,hi⟩
      simp [h1]
  have hlocal (i : Fin n) : ∑ v : Fin (m i), g i v =
      (m i : ℚ) * (if f i = y then 1 - weights m i else 1) := by
    by_cases h : f i = y
    · have hg (v : Fin (m i)) : g i v = 1 - if v = r i then (1:ℚ) else 0 := by
        by_cases h' : v = r i <;> simp [g,h,h']
      simp_rw [hg]
      rw [Finset.sum_sub_distrib]
      simp [h,weights]
      have hne : (m i : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
      field_simp
    · simp [g,h]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum, show (∏ i, ∑ v : Fin (m i), g i v) =
      ∏ i, (m i : ℚ) * (if f i = y then 1 - weights m i else 1) by simp_rw [hlocal]]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (Finset.prod_filter (fun i => f i = y) (fun i => 1 - weights m i)).symm

theorem fiber_cover_count (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (f : Fin n → Fin p) (r : ∀ i : Fin n, Fin (m i)) (y : Fin p) :
    (∑ t : (∀ i : Fin n, Fin (m i)),
      if ∃ i, f i = y ∧ t i = r i then (1:ℚ) else 0) =
      (∏ i, (m i : ℚ)) * (1 - ∏ i ∈ fiber f y, (1 - weights m i)) := by
  classical
  have hpoint (t : ∀ i : Fin n, Fin (m i)) :
      (if ∃ i, f i = y ∧ t i = r i then (1:ℚ) else 0) =
      1 - if ¬ ∃ i, f i = y ∧ t i = r i then (1:ℚ) else 0 := by
    by_cases hh : ∃ i, f i = y ∧ t i = r i <;> simp [hh]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib,fiber_miss_count m hm f r y]
  simp [Fintype.card_pi, Nat.cast_prod]
  ring

theorem integerDensity_eq (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (r : Fin n → Fin (commonPeriod p m)) :
    integerDensity p m r =
      fiberDensity (weights m) (fun i => (commonCRT (by omega) m hm hroot hpair (r i)).1) := by
  classical
  let C := commonCRT (show 0 < p by omega) m hm hroot hpair
  let f := fun i => (C (r i)).1
  let v := fun i => (C (r i)).2 i
  have hmap :
      (∑ x : Fin (commonPeriod p m), if ∃ i, x.val % (p*m i) =
        (r i).val % (p*m i) then (1:ℚ) else 0) =
      ∑ z : Fin p × (∀ i : Fin n, Fin (m i)),
        if ∃ i, f i = z.1 ∧ z.2 i = v i then (1:ℚ) else 0 := by
    refine Fintype.sum_equiv C _ _ ?_
    intro x
    have hiff : (∃ i, x.val % (p*m i) = (r i).val % (p*m i)) ↔
        ∃ i, f i = (C x).1 ∧ (C x).2 i = v i := by
      simp only [commonCRT_modEq (by omega) m hm hroot hpair, f,v,C,eq_comm (a := (commonCRT _ m hm hroot hpair x).1)]
    simp only [hiff]
  change integerDensity p m r = fiberDensity (weights m) f
  unfold integerDensity
  rw [hmap,Fintype.sum_prod_type]
  simp_rw [fiber_cover_count m hm f v]
  rw [← Finset.mul_sum,commonPeriod_eq]
  push_cast
  change (∏ i, (m i : ℚ)) * (∑ y : Fin p, (1-∏ i ∈ fiber f y, (1-weights m i))) /
      ((p:ℚ) * ∏ i, (m i : ℚ)) = _
  unfold fiberDensity
  have hP : (0:ℚ) < ∏ i, (m i : ℚ) := Finset.prod_pos
    (fun i _ => by exact_mod_cast hm i)
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp

/-- The maximum covered fraction of the actual common CRT period, across
every residue assignment. Independent cofactors, two excess classes.
The weights are sorted without loss of generality. -/
theorem exact_common_prime_two_excess (hp : 2 ≤ p) (m : Labels p → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hsort : Monotone (weights m)) :
    IsGreatest {v : ℚ | ∃ r : Labels p → Fin (commonPeriod p m),
      integerDensity p m r = v}
      (((∑ i, weights m i) -
       min (triple (low (by omega) (weights m) 0) (low (by omega) (weights m) 1)
          (low (by omega) (weights m) 2))
        (low (by omega) (weights m) 0 * low (by omega) (weights m) 3 +
         low (by omega) (weights m) 1 * low (by omega) (weights m) 2)) / p) := by
  classical
  let C := commonCRT (show 0 < p by omega) m hm hroot hpair
  have h := exact_two_excess_density hp (weights m) (weight_range m hm) hsort
  constructor
  · obtain ⟨f,hf⟩ := h.1
    let r (i : Labels p) := C.symm (f i,fun j => ⟨0,hm j⟩)
    refine ⟨r,?_⟩
    rw [integerDensity_eq (by omega) m hm hroot hpair]
    have hfr : (fun i => (C (r i)).1) = f := by funext i; simp [r]
    rw [show (fun i => (commonCRT (by omega) m hm hroot hpair (r i)).1) = f from hfr]
    exact hf
  · rintro x ⟨r,rfl⟩
    rw [integerDensity_eq (by omega) m hm hroot hpair]
    exact h.2 ⟨_,rfl⟩

#print axioms fiber_miss_count
#print axioms integerDensity_eq
#print axioms exact_common_prime_two_excess
end Erdos278.Overload
