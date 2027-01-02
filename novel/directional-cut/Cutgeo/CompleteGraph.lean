/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

/-!
# Fractional versus integral cut covering on the complete graph

One common unit demand on all `n` vertices of `K_n` with unit edge costs. An allocation
is `c : Fin n → Fin n → ℝ` on ordered pairs (the undirected capacity of `{i, j}` is
`c i j + c j i`). It is *feasible* when every nonempty proper cut carries capacity `≥ 1`.

* `frac_lower`: every feasible `c ≥ 0` costs at least `n / 2`. The certificate is the
  dual packing that puts `1/2` on each singleton cut.
* `cycle_feasible`, `cycle_cost`: the Hamiltonian cycle at capacity `1/2` attains `n / 2`.
* `integral_lower`: every feasible integral allocation costs at least `n - 1`. Its
  support is connected, and a connected graph has at least `n - 1` edges.
* `star_feasible`, `star_cost`: the star attains `n - 1`.
* `integrality_ratio`: the ratio is exactly `2 - 2 / n`.
-/

open Finset

namespace Cutgeo.Complete

noncomputable section

open scoped Classical in
/-- Capacity crossing the cut `A`. -/
def crossing {n : ℕ} (c : Fin n → Fin n → ℝ) (A : Set (Fin n)) : ℝ :=
  ∑ i, ∑ j, if (i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A) then c i j else 0

open scoped Classical in
def cost {n : ℕ} (c : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, c i j

open scoped Classical in
/-- Cut feasibility for one common unit demand on all vertices. -/
def Feasible {n : ℕ} (c : Fin n → Fin n → ℝ) : Prop :=
  ∀ A : Set (Fin n), (∃ v, v ∈ A) → (∃ w, w ∉ A) → 1 ≤ crossing c A

open scoped Classical in
lemma singleton_count {n : ℕ} (c : Fin n → Fin n → ℝ) (i j : Fin n) :
    ∑ v : Fin n, (if (i ∈ ({v} : Set (Fin n)) ∧ j ∉ ({v} : Set (Fin n))) ∨
      (i ∉ ({v} : Set (Fin n)) ∧ j ∈ ({v} : Set (Fin n))) then c i j else 0) =
      if i = j then 0 else 2 * c i j := by
  simp only [Set.mem_singleton_iff]
  split_ifs with hij
  · subst hij
    simp
  · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (univ.filter fun v : Fin n => (i = v ∧ ¬j = v) ∨ (¬i = v ∧ j = v)) = {i, j} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, fun h => hij h.symm⟩
        · exact Or.inr ⟨hij, rfl⟩
    rw [this, card_pair hij]
    norm_num

open scoped Classical in
/-- **Fractional lower bound** `cost ≥ n/2`, certified by singleton cuts. -/
theorem frac_lower {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hf : Feasible c) : (n : ℝ) / 2 ≤ cost c := by
  have hsum : ∑ v : Fin n, crossing c {v} ≤ 2 * cost c := by
    unfold crossing cost
    rw [sum_comm, mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [sum_comm, mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    calc _ = (if i = j then 0 else 2 * c i j) := by convert singleton_count c i j
      _ ≤ 2 * c i j := by
        split_ifs
        · linarith [hc i j]
        · exact le_rfl
  have hone : ∀ v : Fin n, 1 ≤ crossing c {v} := by
    intro v
    refine hf {v} ⟨v, rfl⟩ ?_
    by_cases h : (v : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by
        simp only [Set.mem_singleton_iff] at h'; rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by
        simp only [Set.mem_singleton_iff] at h'; rw [← h'] at h; simp at h⟩
  have : (n : ℝ) ≤ ∑ v : Fin n, crossing c {v} := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun v _ => hone v)
  linarith

/-! ### The Hamiltonian cycle attains `n / 2` -/

open scoped Classical in
/-- Capacity `1/2` on each arc `i → i + 1` of `Fin (m + 2)`. -/
def cycle (m : ℕ) : Fin (m + 2) → Fin (m + 2) → ℝ := fun i j => if j = i + 1 then 1 / 2 else 0

open scoped Classical in
lemma cycle_cost (m : ℕ) : cost (cycle m) = ((m + 2 : ℕ) : ℝ) / 2 := by
  unfold cost cycle
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

open scoped Classical Fin.NatCast in
/-- A nonempty proper subset of the cyclic group is left by some arc `i → i + 1`. -/
lemma exists_exit {m : ℕ} (A : Set (Fin (m + 2))) {v w : Fin (m + 2)} (hv : v ∈ A)
    (hw : w ∉ A) : ∃ i, i ∈ A ∧ i + 1 ∉ A := by
  by_contra hcon'
  have hcon : ∀ i, i ∈ A → i + 1 ∈ A := fun i hi => by
    by_contra h
    exact hcon' ⟨i, hi, h⟩
  have hall : ∀ k : ℕ, v + (Nat.cast k : Fin (m + 2)) ∈ A := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have := hcon _ ih
      rwa [Nat.cast_succ, ← add_assoc]
  apply hw
  have := hall ((w - v : Fin (m + 2)) : ℕ)
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

open scoped Classical in
theorem cycle_feasible (m : ℕ) : Feasible (cycle m) := by
  intro A ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨i, hiA, hi1⟩ := exists_exit A hv hw
  obtain ⟨j, hjA, hj1⟩ := exists_exit Aᶜ (show w ∈ Aᶜ from hw)
    (show v ∉ Aᶜ from fun h => h hv)
  simp only [Set.mem_compl_iff, not_not] at hjA hj1
  have hij : i ≠ j := fun h => hjA (h ▸ hiA)
  unfold crossing cycle
  have hrow : ∀ a : Fin (m + 2), (∑ b, if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then
      (if b = a + 1 then (1 : ℝ) / 2 else 0) else 0) =
      if (a ∈ A ∧ a + 1 ∉ A) ∨ (a ∉ A ∧ a + 1 ∈ A) then 1 / 2 else 0 := by
    intro a
    rw [sum_eq_single (a + 1)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [hrow]
  have hnn : ∀ a ∈ (univ : Finset (Fin (m + 2))),
      0 ≤ (if (a ∈ A ∧ a + 1 ∉ A) ∨ (a ∉ A ∧ a + 1 ∈ A) then (1 : ℝ) / 2 else 0) := by
    intro a _
    split_ifs <;> norm_num
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ {i, j}) (fun a ha _ => hnn a ha)
  rw [sum_pair hij] at hsub
  simp only [hiA, hi1, hjA, hj1, not_true_eq_false, not_false_eq_true, and_self, or_false,
    or_true, ↓reduceIte] at hsub
  linarith

/-! ### Integral allocations cost at least `n - 1` -/

open scoped Classical in
/-- The support graph of an allocation. -/
def support {n : ℕ} (c : Fin n → Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (0 < c i j ∨ 0 < c j i)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
lemma exists_crossing_pos {n : ℕ} (c : Fin n → Fin n → ℕ) (A : Set (Fin n))
    (h : 1 ≤ crossing (fun i j => (c i j : ℝ)) A) :
    ∃ i j, 0 < c i j ∧ ((i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A)) := by
  by_contra hcon'
  have hcon : ∀ i j, 0 < c i j → ¬((i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A)) :=
    fun i j h hx => hcon' ⟨i, j, h, hx⟩
  have : crossing (fun i j => (c i j : ℝ)) A = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split_ifs with hx
    · have := hcon i j
      have h0 : c i j = 0 := by
        by_contra hne
        exact this (Nat.pos_of_ne_zero hne) hx
      simp [h0]
    · rfl
  linarith

open scoped Classical in
lemma support_connected {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Fin n → ℕ)
    (hf : Feasible (fun i j => (c i j : ℝ))) : (support c).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  by_contra huv
  let A : Set (Fin n) := {w | (support c).Reachable u w}
  obtain ⟨i, j, hpos, hx⟩ :=
    exists_crossing_pos c A (hf A ⟨u, SimpleGraph.Reachable.refl u⟩ ⟨v, huv⟩)
  have hij : i ≠ j := by
    rintro rfl
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> contradiction
  have hadj : (support c).Adj i j := ⟨hij, Or.inl hpos⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (SimpleGraph.Reachable.trans h1 hadj.reachable)
  · exact h1 (SimpleGraph.Reachable.trans h2 hadj.symm.reachable)

open scoped Classical in
/-- **Integral lower bound** `n - 1 ≤ cost`. -/
theorem integral_lower {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Fin n → ℕ)
    (hf : Feasible (fun i j => (c i j : ℝ))) :
    (n : ℝ) - 1 ≤ cost (fun i j => (c i j : ℝ)) := by
  have hconn := support_connected hn c hf
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h1
  have hdeg : ∀ v, (support c).degree v ≤ ∑ j, (c v j + c j v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc ((support c).neighborFinset v).card = ∑ j ∈ (support c).neighborFinset v, 1 := by
          simp
      _ ≤ ∑ j ∈ (support c).neighborFinset v, (c v j + c j v) := by
          refine sum_le_sum (fun j hj => ?_)
          rw [SimpleGraph.mem_neighborFinset] at hj
          rcases hj.2 with h | h <;> omega
      _ ≤ ∑ j, (c v j + c j v) := sum_le_sum_of_subset (subset_univ _)
  have h2 : 2 * (support c).edgeFinset.card ≤ 2 * ∑ i, ∑ j, c i j := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ v, (support c).degree v ≤ ∑ v, ∑ j, (c v j + c j v) := sum_le_sum (fun v _ => hdeg v)
      _ = 2 * ∑ i, ∑ j, c i j := by
          simp_rw [sum_add_distrib]
          rw [sum_comm (f := fun v j => c j v)]
          ring
  have h3 : (n : ℝ) ≤ ((∑ i, ∑ j, c i j : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
  unfold cost
  push_cast at h3 ⊢
  linarith

open scoped Classical in
/-- The star at vertex `0` attains `n - 1`. -/
def star (m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => if i = 0 ∧ j ≠ 0 then 1 else 0

open scoped Classical in
lemma star_cost (m : ℕ) : cost (star m) = ((m + 1 : ℕ) : ℝ) - 1 := by
  unfold cost star
  rw [Fin.sum_univ_succ]
  simp only [true_and, Fin.succ_ne_zero, false_and, ↓reduceIte, sum_const_zero, add_zero]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun j : Fin (m + 1) => j ≠ 0) = univ.erase 0 := by
    ext j
    simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  push_cast
  ring

open scoped Classical in
theorem star_feasible (m : ℕ) : Feasible (star m) := by
  intro A ⟨v, hv⟩ ⟨w, hw⟩
  unfold crossing star
  have hnn : ∀ i j : Fin (m + 1), 0 ≤ (if (i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A) then
      (if i = 0 ∧ j ≠ 0 then (1 : ℝ) else 0) else 0) := by
    intro i j
    split_ifs <;> norm_num
  have key : ∀ j : Fin (m + 1), j ≠ 0 → ((0 ∈ A ∧ j ∉ A) ∨ (0 ∉ A ∧ j ∈ A)) →
      1 ≤ crossing (star m) A := by
    intro j hj hx
    unfold crossing star
    calc (1 : ℝ) = if (0 ∈ A ∧ j ∉ A) ∨ (0 ∉ A ∧ j ∈ A) then
          (if (0 : Fin (m + 1)) = 0 ∧ j ≠ 0 then (1 : ℝ) else 0) else 0 := by
          simp [hx, hj]
      _ ≤ ∑ j', (if (0 ∈ A ∧ j' ∉ A) ∨ (0 ∉ A ∧ j' ∈ A) then
          (if (0 : Fin (m + 1)) = 0 ∧ j' ≠ 0 then (1 : ℝ) else 0) else 0) :=
          single_le_sum (fun j' _ => hnn 0 j') (mem_univ j)
      _ ≤ _ := single_le_sum (f := fun i => ∑ j', (if (i ∈ A ∧ j' ∉ A) ∨ (i ∉ A ∧ j' ∈ A) then
          (if i = 0 ∧ j' ≠ 0 then (1 : ℝ) else 0) else 0))
          (fun i _ => sum_nonneg (fun j' _ => hnn i j')) (mem_univ 0)
  by_cases h0 : (0 : Fin (m + 1)) ∈ A
  · have hw0 : w ≠ 0 := fun h => hw (h ▸ h0)
    exact key w hw0 (Or.inl ⟨h0, hw⟩)
  · have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
    exact key v hv0 (Or.inr ⟨h0, hv⟩)

open scoped Classical in
/-- **Sharp integrality ratio** `(n - 1) / (n / 2) = 2 - 2 / n`. -/
theorem integrality_ratio {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 1) / ((n : ℝ) / 2) = 2 - 2 / n := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

end

end Cutgeo.Complete
