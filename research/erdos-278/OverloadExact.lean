/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadTwo

open scoped BigOperators
open Finset
namespace Erdos278.Overload

variable {p : ℕ}

/-- Reserve one triple fiber and make every other fiber a singleton. -/
def tripleAssign (hp : 2 ≤ p) (i : Fin (p+2)) : Fin p :=
  ⟨if i.val < 3 then 0 else i.val-2, by split <;> omega⟩

/-- Reserve outside-in pairs; all remaining fibers are singletons. -/
def pairsAssign (hp : 2 ≤ p) (i : Fin (p+2)) : Fin p :=
  ⟨if i.val = 0 ∨ i.val = 3 then 0 else if i.val < 3 then 1 else i.val-2,
    by
      split
      · omega
      · split <;> omega⟩

private def ix (hp : 2 ≤ p) (i : Fin 4) : Fin (p+2) := ⟨i,by omega⟩

theorem triple_fiber_zero (hp : 2 ≤ p) :
    fiber (tripleAssign hp) ⟨0,by omega⟩ = {ix hp 0, ix hp 1, ix hp 2} := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
    tripleAssign,ix,Fin.ext_iff]
  change (if i.val < 3 then 0 else i.val-2) = 0 ↔ i.val=0 ∨ i.val=1 ∨ i.val=2
  split <;> omega

theorem triple_fiber_other (hp : 2 ≤ p) (y : Fin p) (hy : y.val ≠ 0) :
    fiber (tripleAssign hp) y = {⟨y.val+2,by omega⟩} := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,mem_singleton,tripleAssign,Fin.ext_iff]
  split <;> omega

theorem pairs_fiber_zero (hp : 2 ≤ p) :
    fiber (pairsAssign hp) ⟨0,by omega⟩ = {ix hp 0, ix hp 3} := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
    pairsAssign,ix,Fin.ext_iff]
  change (if i.val = 0 ∨ i.val = 3 then 0 else if i.val < 3 then 1 else i.val-2) = 0 ↔ i.val=0 ∨ i.val=3
  split
  · omega
  · split <;> omega

theorem pairs_fiber_one (hp : 2 ≤ p) :
    fiber (pairsAssign hp) ⟨1,by omega⟩ = {ix hp 1, ix hp 2} := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
    pairsAssign,ix,Fin.ext_iff]
  change (if i.val = 0 ∨ i.val = 3 then 0 else if i.val < 3 then 1 else i.val-2) = 1 ↔ i.val=1 ∨ i.val=2
  split
  · omega
  · split <;> omega

theorem pairs_fiber_other (hp : 2 ≤ p) (y : Fin p) (hy0 : y.val ≠ 0)
    (hy1 : y.val ≠ 1) :
    fiber (pairsAssign hp) y = {⟨y.val+2,by omega⟩} := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,mem_singleton,pairsAssign,Fin.ext_iff]
  split
  · omega
  · split <;> omega

theorem triple_attains (hp : 2 ≤ p) (w : Fin (p+2) → ℚ) :
    totalLoss w (tripleAssign hp) =
      triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2) := by
  classical
  unfold totalLoss
  let y : Fin p := ⟨0,by omega⟩
  rw [Finset.sum_eq_single y]
  · rw [triple_fiber_zero]
    exact loss_triple w
      (by simp [ix]) (by simp [ix,Fin.ext_iff])
      (by simp [ix,Fin.ext_iff])
  · intro z _ hz
    rw [triple_fiber_other hp z (by intro h; apply hz; exact Fin.ext h)]
    simp
  · simp

theorem pairs_attain (hp : 2 ≤ p) (w : Fin (p+2) → ℚ) :
    totalLoss w (pairsAssign hp) =
      low (by omega) w 0 * low (by omega) w 3 +
        low (by omega) w 1 * low (by omega) w 2 := by
  classical
  unfold totalLoss
  let y : Fin p := ⟨0,by omega⟩
  let z : Fin p := ⟨1,by omega⟩
  have hyz : y ≠ z := by simp [y,z,Fin.ext_iff]
  have hsub : ({y,z} : Finset (Fin p)) ⊆ univ := subset_univ _
  have he :
      ∑ i ∈ ({y,z} : Finset (Fin p)), loss w (fiber (pairsAssign hp) i) =
      ∑ i : Fin p, loss w (fiber (pairsAssign hp) i) := by
    apply Finset.sum_subset hsub
    intro i _ hi
    have hi' : i ≠ y ∧ i ≠ z := by simpa using hi
    rw [pairs_fiber_other hp i (by intro h; exact hi'.1 (Fin.ext h))
      (by intro h; exact hi'.2 (Fin.ext h))]
    simp
  rw [← he,Finset.sum_insert (by simpa using hyz),Finset.sum_singleton]
  rw [pairs_fiber_zero,pairs_fiber_one,loss_pair,loss_pair]
  · rfl
  · simp [ix,Fin.ext_iff]
  · simp [ix,Fin.ext_iff]

/-- Exact two-excess optimization over *all* common-residue assignments,
including non-surjective assignments and ties in the weights. -/
theorem exact_two_excess (hp : 2 ≤ p) (w : Fin (p+2) → ℚ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : Monotone w) :
    IsLeast {v : ℚ | ∃ f : Fin (p+2) → Fin p, totalLoss w f = v}
      (min (triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2))
        (low (by omega) w 0 * low (by omega) w 3 +
         low (by omega) w 1 * low (by omega) w 2)) := by
  constructor
  · rcases le_total
      (triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2))
      (low (by omega) w 0 * low (by omega) w 3 + low (by omega) w 1 * low (by omega) w 2) with h|h
    · exact ⟨tripleAssign hp, (triple_attains hp w).trans (min_eq_left h).symm⟩
    · exact ⟨pairsAssign hp, (pairs_attain hp w).trans (min_eq_right h).symm⟩
  · rintro x ⟨f,rfl⟩
    exact two_excess_lower hp w hw hm f

/-- Normalized coverage of independent cofactor coordinates, in p fibers. -/
def fiberDensity {n : ℕ} (w : Fin n → ℚ) (f : Fin n → Fin p) : ℚ :=
  (∑ y : Fin p, (1 - ∏ i ∈ fiber f y, (1 - w i))) / p

theorem fiberDensity_eq {n : ℕ} (_hp : 0 < p) (w : Fin n → ℚ)
    (f : Fin n → Fin p) :
    fiberDensity w f = ((∑ i, w i) - totalLoss w f) / p := by
  classical
  unfold fiberDensity totalLoss loss
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h : (∑ y : Fin p, ∑ i ∈ fiber f y, w i) = ∑ i, w i := by
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ) (g := f) (fun _ _ => mem_univ _) w
  rw [h]
  ring

theorem exact_two_excess_density (hp : 2 ≤ p) (w : Fin (p+2) → ℚ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : Monotone w) :
    IsGreatest {v : ℚ | ∃ f : Fin (p+2) → Fin p, fiberDensity w f = v}
      (((∑ i, w i) -
       min (triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2))
        (low (by omega) w 0 * low (by omega) w 3 +
         low (by omega) w 1 * low (by omega) w 2)) / p) := by
  have h := exact_two_excess hp w hw hm
  constructor
  · obtain ⟨f,hf⟩ := h.1
    exact ⟨f, by rw [fiberDensity_eq (by omega), hf]⟩
  · rintro x ⟨f,rfl⟩
    rw [fiberDensity_eq (by omega)]
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (h.2 ⟨f,rfl⟩) _) (by positivity)

#print axioms exact_two_excess
#print axioms exact_two_excess_density
#print axioms collision_choice
#print axioms collision_tie
end Erdos278.Overload
