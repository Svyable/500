module

public import WeightedCut
public import Fiedler1973.Examples.PathCycle

@[expose] public section

set_option maxHeartbeats 2000000
open scoped BigOperators
open Finset Matrix SimpleGraph

namespace Svyable.WeightedCut

variable {E : Type*} [Fintype E]

/-- Fiedler's sharp constant extended to arbitrary real capacities using
the sorted path domination and the donor's discrete Wirtinger theorem. -/
theorem weighted_minCut_rayleigh {n : ℕ} (a b : E → Fin n) (w : E → ℝ)
    (κ : ℝ) (x : Fin n → ℝ) (hκ : 0 ≤ κ) (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → κ ≤ cutWeight a b w S)
    (hx : ∑ i, x i = 0) :
    (2*κ*(1-Real.cos (Real.pi/n))) * (∑ i, x i^2) ≤ edgeEnergy a b w x := by
  let y := sortedExtend x (Tuple.sort x)
  have hys : (∑ k ∈ range n, y k) = 0 :=
    (sortedExtend_sum x (Tuple.sort x) id).trans hx
  have hyq : ∑ k ∈ range n, y k^2 = ∑ i, x i^2 :=
    sortedExtend_sum x (Tuple.sort x) (fun z => z^2)
  have hW := Finset.wirtinger_path n y hys
  rw [hyq] at hW
  have hW' : 2*(1-Real.cos (Real.pi/n))*(∑ i, x i^2) ≤
      ∑ k ∈ range (n-1), (y (k+1)-y k)^2 := by
    calc
      _ ≤ ∑ k ∈ range (n-1), (y k-y (k+1))^2 := hW
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = κ*(2*(1-Real.cos (Real.pi/n))*(∑ i, x i^2)) := by ring
    _ ≤ κ*(∑ k ∈ range (n-1), (y (k+1)-y k)^2) :=
      mul_le_mul_of_nonneg_left hW' hκ
    _ ≤ _ := cut_energy_dominates_path a b w κ x hw hcut

/-- This is exactly the aggregate Rayleigh input of the switching certificate:
take all time-labelled edges as one weighted edge family. -/
theorem aggregate_minCut_rayleigh {n m : ℕ} (a b : Fin m → E → Fin n)
    (w : Fin m → E → ℝ) (κ : ℝ) (x : Fin n → ℝ) (hκ : 0 ≤ κ)
    (hw : ∀ t e, 0 ≤ w t e)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      κ ≤ cutWeight (fun p : Fin m × E => a p.1 p.2)
        (fun p => b p.1 p.2) (fun p => w p.1 p.2) S)
    (hx : ∑ i, x i=0) :
    (2*κ*(1-Real.cos (Real.pi/n))) * (∑ i, x i^2) ≤
      ∑ t, edgeEnergy (a t) (b t) (w t) x := by
  simpa only [edgeEnergy,Fintype.sum_prod_type] using
    weighted_minCut_rayleigh (fun p : Fin m × E => a p.1 p.2)
      (fun p => b p.1 p.2) (fun p => w p.1 p.2) κ x hκ
      (fun p => hw p.1 p.2) hcut hx

/-- An undirected path represented by two oriented half-weight records per
edge. Non-adjacent ordered pairs have weight zero. -/
noncomputable def pathPairWeight (n : ℕ) (κ : ℝ) (p : Fin n × Fin n) : ℝ :=
  if (pathGraph n).Adj p.1 p.2 then κ/2 else 0

theorem pathPairWeight_nonneg (n : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (p : Fin n × Fin n) :
    0 ≤ pathPairWeight n κ p := by
  unfold pathPairWeight
  split_ifs <;> positivity

theorem pathPair_energy {n : ℕ} (κ : ℝ) (x : Fin n → ℝ) :
    edgeEnergy Prod.fst Prod.snd (pathPairWeight n κ) x =
      κ*(x ⬝ᵥ (pathGraph n).lapMatrix ℝ *ᵥ x) := by
  rw [Fiedler1973.dotProduct_lapMatrix_mulVec]
  unfold edgeEnergy pathPairWeight
  rw [Fintype.sum_prod_type]
  rw [show κ*((∑ i, ∑ j, if (pathGraph n).Adj i j then (x i-x j)^2 else 0)/2) =
    (κ/2)*(∑ i, ∑ j, if (pathGraph n).Adj i j then (x i-x j)^2 else 0) by ring]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- A nontrivial cut of a path contains an adjacency edge, proved by
membership propagation along consecutive vertices. -/
private theorem path_crossing {m : ℕ} (S : Finset (Fin (m+1)))
    (hS : S.Nonempty) (hne : S ≠ univ) :
    ∃ i j : Fin (m+1), (pathGraph (m+1)).Adj i j ∧ i∈S ∧ j∉S := by
  classical
  by_contra h
  have hmem : ∀ e : Fin m, e.castSucc ∈ S ↔ e.succ ∈ S := by
    intro e
    have hadj : (pathGraph (m+1)).Adj e.castSucc e.succ := by
      simp [pathGraph_adj]
    constructor
    · intro ha
      by_contra hb
      exact h ⟨_,_,hadj,ha,hb⟩
    · intro hb
      by_contra ha
      exact h ⟨_,_,hadj.symm,hb,ha⟩
  have hh : ∀ i : Fin (m+1), i∈S ↔ (0 : Fin (m+1)) ∈ S := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ e ih => exact (hmem e).symm.trans ih
  obtain ⟨i,hi⟩ := hS
  apply hne
  exact Finset.eq_univ_of_forall fun j => (hh j).mpr ((hh i).mp hi)

theorem pathPair_cut_lower {m : ℕ} (κ : ℝ) (hκ : 0 ≤ κ)
    (S : Finset (Fin (m+1))) (hS : S.Nonempty) (hne : S ≠ univ) :
    κ ≤ cutWeight Prod.fst Prod.snd (pathPairWeight (m+1) κ) S := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := path_crossing S hS hne
  let p := (i,j)
  let q := (j,i)
  have hpq : p ≠ q := fun h => hij.ne (congrArg Prod.fst h)
  let f := fun p : Fin (m+1) × Fin (m+1) =>
    if (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)
      then pathPairWeight (m+1) κ p else 0
  have hp : f p = κ/2 := by simp [f,p,pathPairWeight,hij,hi,hj]
  have hq : f q = κ/2 := by simp [f,q,pathPairWeight,hij.symm,hi,hj]
  have hsub : ({p,q} : Finset _) ⊆ univ := Finset.subset_univ _
  change κ ≤ ∑ p, f p
  calc
    κ = ∑ r ∈ ({p,q} : Finset _), f r := by
      rw [Finset.sum_pair hpq,hp,hq]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by
      unfold f
      split_ifs
      · exact pathPairWeight_nonneg _ _ hκ _
      · exact le_rfl

/-- The singleton end cut has precisely κ capacity. -/
theorem pathPair_cut_end {m : ℕ} (hm : 0 < m) (κ : ℝ) :
    cutWeight Prod.fst Prod.snd (pathPairWeight (m+1) κ) ({0} : Finset (Fin (m+1))) = κ := by
  classical
  let i : Fin (m+1) := 0
  let j : Fin (m+1) := ⟨1, by omega⟩
  let p := (i,j)
  let q := (j,i)
  have hpq : p ≠ q := by
    intro h
    have := congrArg (fun r : Fin (m+1) × Fin (m+1) => (r.1 : ℕ)) h
    simp [p,q,i,j] at this
  have hS : ∀ r : Fin (m+1) × Fin (m+1),
      (if (r.1 ∈ ({0} : Finset _) ∧ r.2 ∉ ({0} : Finset _)) ∨
          (r.2 ∈ ({0} : Finset _) ∧ r.1 ∉ ({0} : Finset _))
        then pathPairWeight (m+1) κ r else 0) =
        if r∈({p,q} : Finset _) then κ/2 else 0 := by
    intro r
    obtain ⟨u,v⟩ := r
    have hu : u=0 ↔ (u:ℕ)=0 := by
      constructor
      · intro h; subst u; rfl
      · intro h; exact Fin.ext h
    have hv : v=0 ↔ (v:ℕ)=0 := by
      constructor
      · intro h; subst v; rfl
      · intro h; exact Fin.ext h
    simp only [mem_singleton,pathPairWeight,mem_insert,Prod.mk.injEq,p,q,i]
    simp only [pathGraph_adj]
    have hj : ∀ z : Fin (m+1), z=j ↔ (z:ℕ)=1 := by
      intro z
      constructor
      · intro h; subst z; rfl
      · intro h; exact Fin.ext h
    simp only [hu,hv,hj]
    split_ifs <;> first | omega | rfl
  unfold cutWeight
  rw [Finset.sum_congr rfl (fun r _ => hS r), ← Finset.sum_filter]
  have hfilter : univ.filter (fun r => r∈({p,q} : Finset _)) = {p,q} := by ext r; simp
  rw [hfilter,Finset.sum_pair hpq]
  ring

/-- Weighted path attains the exact gap, not just an upper certificate.
For any m≥1 and κ≥0 we exhibit a unit mean-zero opinion attaining the lower bound. -/
theorem pathPair_achieves {m : ℕ} (hm : 0 < m) (κ : ℝ) :
    ∃ x : Fin (m+1) → ℝ, (∑ i, x i)=0 ∧ (∑ i, x i^2)=1 ∧
      edgeEnergy Prod.fst Prod.snd (pathPairWeight (m+1) κ) x =
        2*κ*(1-Real.cos (Real.pi/(m+1))) := by
  classical
  have hn : 2 ≤ m+1 := by omega
  let : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨x,hx,hval⟩ := (Fiedler1973.algebraicConnectivity_isLeast (pathGraph (m+1))).1
  have hsum : ∑ i, x i = 0 := by simpa [Fiedler1973.W,dotProduct] using hx.2
  have hnorm : ∑ i, x i^2 = 1 := by simpa [Fiedler1973.W,dotProduct,pow_two] using hx.1
  refine ⟨x,hsum,hnorm,?_⟩
  change x ⬝ᵥ (pathGraph (m+1)).lapMatrix ℝ *ᵥ x = _ at hval
  rw [pathPair_energy,hval,Fiedler1973.algebraicConnectivity_pathGraph hn]
  push_cast
  ring

#print axioms weighted_minCut_rayleigh
#print axioms aggregate_minCut_rayleigh
#print axioms pathPair_energy
#print axioms pathPair_cut_lower
#print axioms pathPair_cut_end
#print axioms pathPair_achieves

end Svyable.WeightedCut
