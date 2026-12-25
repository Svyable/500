module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 2000000
open scoped BigOperators
open Finset

namespace Svyable.WeightedCut

variable {E : Type*} [Fintype E]

/-- Named weighted edges (parallel edges allowed). Each edge is paid once. -/
noncomputable def edgeEnergy {n : ℕ} (a b : E → Fin n) (w : E → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ e, w e * (x (a e)-x (b e))^2

/-- Capacity of the cut, independent of the arbitrary orientation of an edge. -/
noncomputable def cutWeight {n : ℕ} (a b : E → Fin n) (w : E → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ e, if (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S) then w e else 0

def crosses (i j k : ℕ) : Prop :=
  (i ≤ k ∧ k < j) ∨ (j ≤ k ∧ k < i)

instance (i j k : ℕ) : Decidable (crosses i j k) := by unfold crosses; infer_instance

/-- One edge crossing several consecutive levels pays each corresponding square. -/
private theorem interval_sq_le (y : ℕ → ℝ) (n i j : ℕ)
    (hij : i ≤ j) (hj : j < n) (hy : ∀ k, k+1 < n → y k ≤ y (k+1)) :
    (∑ k ∈ range (n-1), if i ≤ k ∧ k < j then (y (k+1)-y k)^2 else 0) ≤
      (y j-y i)^2 := by
  rw [← Finset.sum_filter]
  have hf : (range (n-1)).filter (fun k => i ≤ k ∧ k < j) = Ico i j := by
    ext k
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [hf]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Ico i j)
    (f := fun k => y (k+1)-y k) (fun k hk => by
      have hkj := (mem_Ico.mp hk).2
      exact sub_nonneg.mpr (hy k (by omega)))
  rwa [Finset.sum_Ico_sub y hij] at h

theorem crossed_levels_le (y : ℕ → ℝ) (n i j : ℕ)
    (hi : i < n) (hj : j < n) (hy : ∀ k, k+1 < n → y k ≤ y (k+1)) :
    (∑ k ∈ range (n-1), if crosses i j k then (y (k+1)-y k)^2 else 0) ≤
      (y j-y i)^2 := by
  rcases le_total i j with h | h
  · have hc : ∀ k, crosses i j k ↔ i ≤ k ∧ k < j := by
      intro k; unfold crosses; omega
    simpa only [hc] using interval_sq_le y n i j h hj hy
  · have hc : ∀ k, crosses i j k ↔ j ≤ k ∧ k < i := by
      intro k; unfold crosses; omega
    have he : (y i-y j)^2 = (y j-y i)^2 := by ring
    simpa only [hc,he] using interval_sq_le y n j i h hi hy

/-- Rank-ordered initial segments; the map is the sorting permutation's inverse. -/
def rankPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => (σ.symm i : ℕ) ≤ k)

theorem prefix_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k+1 < n) : (rankPrefix σ k).Nonempty := by
  refine ⟨σ ⟨0, by omega⟩, ?_⟩
  simp [rankPrefix]

theorem prefix_ne_univ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k+1 < n) : rankPrefix σ k ≠ univ := by
  intro h
  have hp : σ ⟨k+1,hk⟩ ∈ rankPrefix σ k := by rw [h]; exact mem_univ _
  simp [rankPrefix] at hp

/-- Coordinates in sorted order on the occupied finite range. -/
noncomputable def sortedExtend {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  if h : k < n then x (σ ⟨k,h⟩) else 0

theorem sortedExtend_fin {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    sortedExtend x σ i = x (σ i) := by
  simp [sortedExtend, i.isLt]

theorem sortedExtend_sum {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (g : ℝ → ℝ) :
    ∑ k ∈ range n, g (sortedExtend x σ k) = ∑ i, g (x i) := by
  rw [Finset.sum_range]
  simp only [sortedExtend_fin]
  exact Equiv.sum_comp σ (fun i => g (x i))

/-- Sharp universal comparison: a min-cut lower bound turns the arbitrary
weighted graph's energy into a scaled path energy of its sorted coordinates. -/
theorem cut_energy_dominates_path {n : ℕ} (a b : E → Fin n) (w : E → ℝ)
    (κ : ℝ) (x : Fin n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → κ ≤ cutWeight a b w S) :
    κ * (∑ k ∈ range (n-1),
      (sortedExtend x (Tuple.sort x) (k+1)-sortedExtend x (Tuple.sort x) k)^2) ≤
      edgeEnergy a b w x := by
  let σ := Tuple.sort x
  let y := sortedExtend x σ
  let d := fun k => (y (k+1)-y k)^2
  have hy : ∀ k, k+1 < n → y k ≤ y (k+1) := by
    intro k hk
    have hk' : k<n := by omega
    have hm := Tuple.monotone_sort x
    have horder : (⟨k,hk'⟩ : Fin n) ≤ ⟨k+1,hk⟩ := by
      change k ≤ k+1
      omega
    simpa only [Function.comp_apply, y, sortedExtend, dite_eq_left hk, dite_eq_left hk'] using hm horder
  have hprefix (k : ℕ) (hk : k ∈ range (n-1)) :
      κ ≤ cutWeight a b w (rankPrefix σ k) :=
    hcut _ (prefix_nonempty σ k (by have := mem_range.mp hk; omega))
      (prefix_ne_univ σ k (by have := mem_range.mp hk; omega))
  change κ*(∑ k ∈ range (n-1), d k) ≤ _
  calc
    _ ≤ ∑ k ∈ range (n-1), cutWeight a b w (rankPrefix σ k)*d k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hprefix k hk) (by positivity)
    _ = ∑ k ∈ range (n-1), ∑ e,
        if crosses (σ.symm (a e)) (σ.symm (b e)) k then w e*d k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      unfold cutWeight
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      simp only [rankPrefix,mem_filter,mem_univ,true_and,not_le,crosses]
      split_ifs <;> first | ring | omega
    _ = ∑ e, ∑ k ∈ range (n-1),
        if crosses (σ.symm (a e)) (σ.symm (b e)) k then w e*d k else 0 := Finset.sum_comm
    _ ≤ edgeEnergy a b w x := by
      unfold edgeEnergy
      apply Finset.sum_le_sum
      intro e _
      have he : (∑ k ∈ range (n-1),
          if crosses (σ.symm (a e)) (σ.symm (b e)) k then w e*d k else 0) =
          w e * ∑ k ∈ range (n-1),
          if crosses (σ.symm (a e)) (σ.symm (b e)) k then d k else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (hw e)
      have h := crossed_levels_le y n (σ.symm (a e)) (σ.symm (b e))
        (σ.symm (a e)).isLt (σ.symm (b e)).isLt hy
      have ha : y (σ.symm (a e)) = x (a e) := by simp [y,sortedExtend_fin]
      have hb : y (σ.symm (b e)) = x (b e) := by simp [y,sortedExtend_fin]
      rw [ha,hb] at h
      rw [show (x (b e)-x (a e))^2 = (x (a e)-x (b e))^2 by ring] at h
      exact h

#print axioms crossed_levels_le
#print axioms prefix_nonempty
#print axioms prefix_ne_univ
#print axioms sortedExtend_sum
#print axioms cut_energy_dominates_path

end Svyable.WeightedCut
