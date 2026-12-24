/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Reusable deterministic slack-coordinate compression for finite positive budgets.
-/
import Mathlib.Tactic
open Finset
namespace Svyable.BudgetCompression

theorem sum_excess_decomposition {ι : Type*} (K : Finset ι) (w : ι→ℕ)
    (hp : ∀ k∈K,0<w k) :
    (∑ k∈K,w k)=K.card+∑ k∈K,(w k-1) := by
  calc
    _ = ∑ k∈K,(1+(w k-1)) := by
      apply sum_congr rfl
      intro k hk
      have h := hp k hk
      omega
    _ = _ := by rw [sum_add_distrib]; simp

theorem excess_budget {ι : Type*} (K : Finset ι) (w : ι→ℕ) (B : ℕ)
    (hp : ∀ k∈K,0<w k) (hs : ∑ k∈K,w k≤B) :
    K.card≤B ∧ ∑ k∈K,(w k-1)≤B-K.card := by
  have he := sum_excess_decomposition K w hp
  omega

/-- The expensive keys are charged exactly by the surplus budget. -/
theorem expensive_support_le {ι : Type*} (K : Finset ι) (w : ι→ℕ) (B : ℕ)
    (hp : ∀ k∈K,0<w k) (hs : ∑ k∈K,w k≤B) :
    (K.filter fun k=>2≤w k).card≤B-K.card := by
  classical
  let S := K.filter fun k=>2≤w k
  have he := (excess_budget K w B hp hs).2
  have hsub : S⊆K := filter_subset _ _
  have h₁ : S.card≤∑ k∈S,(w k-1) := by
    calc
      _ = ∑ _k∈S,(1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have hw := (mem_filter.mp hk).2
        omega
  exact (h₁.trans (sum_le_sum_of_subset hsub)).trans he

/-- Any subcollection can consume only its mandatory units plus the *global*
surplus, rather than a separate budget for every overlap. -/
theorem subset_budget {ι : Type*} (K S : Finset ι) (w : ι→ℕ) (B : ℕ)
    (hSK : S⊆K) (hp : ∀ k∈K,0<w k) (hs : ∑ k∈K,w k≤B) :
    ∑ k∈S,w k≤S.card+(B-K.card) := by
  have he := sum_excess_decomposition S w (fun k hk=>hp k (hSK hk))
  have hle : ∑ k∈S,(w k-1)≤∑ k∈K,(w k-1) := sum_le_sum_of_subset hSK
  have hb := (excess_budget K w B hp hs).2
  omega

/-- Search allocations in surplus coordinates, not original weights.
No allocation is lost; the map and its inverse are exact. -/
noncomputable def allocationEquiv {ι : Type*} [Fintype ι] (B : ℕ)
    (hB : Fintype.card ι≤B) :
    {w : ι→ℕ // (∀ i,0<w i) ∧ (∑ i,w i)≤B} ≃
      {e : ι→ℕ // (∑ i,e i)≤B-Fintype.card ι} where
  toFun w := ⟨fun i=>w.1 i-1,by
    have h := excess_budget (Finset.univ : Finset ι) w.1 B (by intro i _;exact w.2.1 i) w.2.2
    simpa using h.2⟩
  invFun e := ⟨fun i=>e.1 i+1,by
    refine ⟨by intro i; exact Nat.zero_lt_succ _,?_⟩
    rw [sum_add_distrib]
    have he := e.2
    simp only [sum_const,smul_eq_mul,mul_one,card_univ]
    omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change w.1 i-1+1=w.1 i
    have h := w.2.1 i
    omega
  right_inv e := by
    apply Subtype.ext
    funext i
    change e.1 i+1-1=e.1 i
    omega

#print axioms sum_excess_decomposition
#print axioms excess_budget
#print axioms expensive_support_le
#print axioms subset_budget
#print axioms allocationEquiv
end Svyable.BudgetCompression
