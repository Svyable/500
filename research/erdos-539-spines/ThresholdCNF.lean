/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Erdos539
open Finset

namespace Erdos539Threshold

/-- Exact quotient threshold, including target zero. -/
theorem ceilDiv_le_iff {t k b : ℕ} (hk : 0<k) :
    (t+k-1)/k≤b ↔ t≤k*b := by
  rw [←Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk]
  rw [Nat.mul_comm (b+1) k, Nat.mul_succ]
  omega

/-- Turn a variable product lower bound into a conjunction of binary
threshold clauses. All multipliers in the thresholds are constants. -/
theorem product_threshold_cnf {Q a b t : ℕ} (ha : 0<a) (hQ : a≤Q) :
    t≤a*b ↔ ∀ k, 0<k → k≤Q → k<a ∨ (t+k-1)/k≤b := by
  constructor
  · intro h k hk _
    by_cases hka : k<a
    · exact Or.inl hka
    · exact Or.inr ((ceilDiv_le_iff hk).mpr (h.trans (Nat.mul_le_mul_right b (by omega))))
  · intro h
    rcases h a ha hQ with hlt|hle
    · omega
    · exact (ceilDiv_le_iff ha).mp hle

/-- Unary threshold bits charge exactly the weight, not a relaxation. -/
theorem unary_weight_card {Q a : ℕ} (h : a≤Q) :
    ((Icc 1 Q).filter fun k=>k≤a).card=a := by
  have he : (Icc 1 Q).filter (fun k=>k≤a)=Icc 1 a := by
    ext k
    simp only [mem_filter,mem_Icc]
    omega
  rw [he, Nat.card_Icc]
  omega

/-- The combined unary cardinality budget is exactly the total weight. -/
theorem unary_total_card {α : Type*} [DecidableEq α] (S : Finset α) (Q : ℕ)
    (w : α→ℕ) (hw : ∀ i∈S,w i≤Q) :
    ((S ×ˢ Icc 1 Q).filter fun p=>p.2≤w p.1).card=∑ i∈S,w i := by
  classical
  let B := (S ×ˢ Icc 1 Q).filter fun p=>p.2≤w p.1
  have he : B = S.biUnion (fun i=>({i}:Finset α) ×ˢ (Icc 1 Q).filter fun k=>k≤w i) := by
    ext p
    rcases p with ⟨i,k⟩
    simp [B,Finset.mem_biUnion, and_assoc]
  have hd : (S : Set α).PairwiseDisjoint (fun i=>({i}:Finset α) ×ˢ (Icc 1 Q).filter fun k=>k≤w i) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mem_product,mem_singleton,mem_filter] at hp hq
    exact hne (hp.1.symm.trans hq.1)
  rw [show ((S ×ˢ Icc 1 Q).filter fun p=>p.2≤w p.1)=B from rfl,he,Finset.card_biUnion hd]
  apply sum_congr rfl
  intro i hi
  rw [card_product,card_singleton,one_mul,unary_weight_card (hw i hi)]

#print axioms product_threshold_cnf
#print axioms unary_total_card
end Erdos539Threshold
