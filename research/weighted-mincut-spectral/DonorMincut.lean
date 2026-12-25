module

public import DonorSharp
public import Nagamochi1992.Section5.Mincut

@[expose] public section

set_option maxHeartbeats 2000000
open scoped BigOperators
open Finset Graph Nagamochi1992

namespace Svyable.WeightedCut

variable {E : Type*} [Fintype E]

/-- Exact endpoint adapter: no labels or capacities are lost between the
donor's multigraph cuts and the finite incidence cut ledger. -/
theorem cutWeight_eq_donor_capacity {n : ℕ} (G : Graph (Fin n) E)
    (a b : E → Fin n) (c : E → ℝ)
    (hlink : ∀ e u v, G.IsLink e u v ↔
      (u=a e ∧ v=b e) ∨ (u=b e ∧ v=a e))
    (S : Finset (Fin n)) :
    cutWeight a b c S = capacity c (G.edgeCut (S : Set (Fin n))) := by
  classical
  have hfin : (G.edgeCut (S : Set (Fin n))).Finite := Set.toFinite _
  have hf : Finset.univ.filter (fun e => (a e ∈ S ∧ b e ∉ S) ∨
        (b e ∈ S ∧ a e ∉ S)) = hfin.toFinset := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.Finite.mem_toFinset,
      Graph.mem_edgeCut_iff,Finset.mem_coe]
    constructor
    · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
      · exact ⟨a e,b e,(hlink _ _ _).mpr (Or.inl ⟨rfl,rfl⟩),ha,hb⟩
      · exact ⟨b e,a e,(hlink _ _ _).mpr (Or.inr ⟨rfl,rfl⟩),hb,ha⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      rcases (hlink _ _ _).mp huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨hu,hv⟩
      · exact Or.inr ⟨hu,hv⟩
  unfold cutWeight capacity
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hf, Finset.sum_filter]

/-- The donor's actual MINCUT correctness theorem supplies the sharp universal
spectral certificate from an algorithm run, not from an assumed cut lower bound. -/
theorem rayleigh_of_donor_mincut {n : ℕ} (G : Graph (Fin n) E)
    (a b : E → Fin n) (c : E → ℝ) (κ : ℝ)
    (hV : V(G) = Set.univ) (hlink : ∀ e u v, G.IsLink e u v ↔
      (u=a e ∧ v=b e) ∨ (u=b e ∧ v=a e))
    (hN : IsNetwork G c) (hκ : 0 ≤ κ)
    {i : ℕ} {F : Set E} (hrun : Mincut G c i (κ : EReal) F)
    (x : Fin n → ℝ) (hx : ∑ v, x v=0) :
    (2*κ*(1-Real.cos (Real.pi/n)))*(∑ v, x v^2) ≤ edgeEnergy a b c x := by
  classical
  have hval : κ = minCut G c := by
    have h := congrArg EReal.toReal (Mincut.correct hN hrun).1
    simpa using h
  have hc : ∀ e, 0 ≤ c e := fun e => (hN.capacity_pos e
    ((hlink e (a e) (b e)).mpr (Or.inl ⟨rfl,rfl⟩)).edge_mem).le
  apply weighted_minCut_rayleigh a b c κ x hκ hc _ hx
  intro S hS hne
  have hsubset : (S : Set (Fin n)) ⊆ V(G) := by rw [hV]; exact Set.subset_univ _
  have hnonempty : (S : Set (Fin n)).Nonempty := by
    obtain ⟨v,hv⟩ := hS
    exact ⟨v,hv⟩
  have hproper : (S : Set (Fin n)) ≠ V(G) := by
    intro h
    apply hne
    exact Finset.eq_univ_of_forall fun v => by
      change v ∈ (S : Set (Fin n))
      rw [h,hV]; trivial
  rw [cutWeight_eq_donor_capacity G a b c hlink S,hval]
  exact minCut_le_capacity_edgeCut hN hsubset hnonempty hproper

#print axioms cutWeight_eq_donor_capacity
#print axioms rayleigh_of_donor_mincut

end Svyable.WeightedCut
