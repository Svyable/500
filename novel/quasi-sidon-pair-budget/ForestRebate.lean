/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import OverlapLedger
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Forest overlap rebate

Pairwise overlap may overcount a shared output. Charge only edges of
a chosen graph on tags. Each output induces its own graph on the tags
present there. Acyclic induced graphs guarantee that the weighted
edge overlap is at most the cross deficit; equality is exactly local
connectedness. Global acyclicity is a sufficient, not necessary, condition.
-/

open Finset

namespace QuasiSidonBudget

/-- A nonempty finite acyclic graph has at most |V|-1 edges.
Equality holds exactly when it is connected. Reuses Mathlib's spanning
tree extension and tree edge cardinality, without a new forest API. -/
theorem acyclic_edge_count {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 ∧
      (G.edgeFinset.card = Fintype.card V - 1 ↔ G.Connected) := by
  classical
  obtain ⟨F,hGF,_,hF⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) hG
  have he := hF.card_edgeFinset
  have hs : G.edgeFinset ⊆ F.edgeFinset := SimpleGraph.edgeFinset_mono hGF
  have hc := card_le_card hs
  refine ⟨by omega,?_⟩
  constructor
  · intro h
    have hcard : F.edgeFinset.card ≤ G.edgeFinset.card := by omega
    have heq := eq_of_subset_of_card_le hs hcard
    have hg := SimpleGraph.edgeFinset_inj.1 heq
    rw [hg]
    exact hF.connected
  · intro h
    have ht : G.IsTree := ⟨h,hG⟩
    have := ht.card_edgeFinset
    omega

section Rebate

variable {α β κ : Type*} [DecidableEq β] [DecidableEq κ] [Fintype κ]

/-- Number of graph edges whose two tags contain the given output. -/
def outputEdgeCount (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj] (y : β) : ℕ :=
  (G.edgeFinset.filter fun e => e.toFinset ⊆ outputTags P f tag y).card

/-- Total output-weighted charge paid by selected graph edges. -/
def forestCharge (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj] : ℕ :=
  ∑ y ∈ P.image f, outputEdgeCount P f tag G y

/-- The charge is literally a sum of intersection sizes, one per graph
edge, not an unweighted graph edge count. -/
theorem forestCharge_eq_intersections (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj] :
    forestCharge P f tag G =
      ∑ e ∈ G.edgeFinset, ((P.image f).filter fun y => e.toFinset ⊆ outputTags P f tag y).card := by
  unfold forestCharge outputEdgeCount
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Exact per-output graph transport and tree equality criterion. -/
theorem outputEdgeCount_le_excess (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj] {y : β} (hy : y ∈ P.image f)
    (ha : (G.induce (↑(outputTags P f tag y) : Set κ)).IsAcyclic) :
    outputEdgeCount P f tag G y ≤ tagMultiplicity P f tag y - 1 ∧
      (outputEdgeCount P f tag G y = tagMultiplicity P f tag y - 1 ↔
        (G.induce (↑(outputTags P f tag y) : Set κ)).Connected) := by
  classical
  have hp := tagMultiplicity_pos P f tag hy
  obtain ⟨k,hk⟩ := card_pos.1 hp
  let : Nonempty (↑(outputTags P f tag y) : Set κ) := ⟨⟨k,hk⟩⟩
  have h := acyclic_edge_count (G.induce (↑(outputTags P f tag y) : Set κ)) ha
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) (outputTags P f tag y)] at h
  rw [Fintype.card_of_finset' (p := (↑(outputTags P f tag y) : Set κ)) (outputTags P f tag y) (fun _ => Iff.rfl)] at h
  simpa only [outputEdgeCount,tagMultiplicity] using h

/-- The graph may even have cycles globally: only the graph induced at each
attained output needs to be acyclic. -/
theorem forestCharge_le_cross_of_local (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ha : ∀ y ∈ P.image f, (G.induce (↑(outputTags P f tag y) : Set κ)).IsAcyclic) :
    forestCharge P f tag G ≤ crossDeficit P f tag := by
  rw [forestCharge,crossDeficit_eq_sum_excess]
  exact sum_le_sum fun y hy => (outputEdgeCount_le_excess P f tag G hy (ha y hy)).1

/-- In particular, any one globally acyclic tag graph is a valid rebate. -/
theorem forestCharge_le_cross (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj] (ha : G.IsAcyclic) :
    forestCharge P f tag G ≤ crossDeficit P f tag :=
  forestCharge_le_cross_of_local P f tag G fun _ _ => ha.induce _

/-- There is no slack in a forest rebate iff every attained output induces
a connected graph on its actual tags. Singleton outputs are included. -/
theorem forestCharge_eq_cross_iff (P : Finset α) (f : α → β) (tag : α → κ)
    (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ha : ∀ y ∈ P.image f, (G.induce (↑(outputTags P f tag y) : Set κ)).IsAcyclic) :
    forestCharge P f tag G = crossDeficit P f tag ↔
      ∀ y ∈ P.image f, (G.induce (↑(outputTags P f tag y) : Set κ)).Connected := by
  rw [forestCharge,crossDeficit_eq_sum_excess]
  constructor
  · intro he y hy
    have h := outputEdgeCount_le_excess P f tag G hy (ha y hy)
    apply h.2.1
    by_contra hn
    have hlt := lt_of_le_of_ne h.1 hn
    have hs := sum_lt_sum
      (fun z hz => (outputEdgeCount_le_excess P f tag G hz (ha z hz)).1)
      ⟨y,hy,hlt⟩
    omega
  · intro h
    exact sum_congr rfl fun y hy => (outputEdgeCount_le_excess P f tag G hy (ha y hy)).2.2 (h y hy)

end Rebate

/-- Actual finite incidence ledger: if the same blocker-offset pair is
never counted twice, the entire excess is cross-blocker multiplicity. -/
theorem incidence_cross_eq {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (P : Finset (α × κ)) :
    crossDeficit P Prod.fst Prod.snd = P.card - (P.image Prod.fst).card := by
  rw [crossDeficit,mapDeficit,taggedImage_snd,taggedImage,card_image_of_injOn]
  intro x _ y _ h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Charging forest overlaps subtracts from the incidence upper bound on
the number of blocked outputs. This is a finite union upper bound, not a
lower bound on the size of that union. -/
theorem incidence_union_add_forest_le {α κ : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    (P : Finset (α × κ)) (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ha : ∀ y ∈ P.image Prod.fst, (G.induce (↑(outputTags P Prod.fst Prod.snd y) : Set κ)).IsAcyclic) :
    (P.image Prod.fst).card + forestCharge P Prod.fst Prod.snd G ≤ P.card := by
  have h := forestCharge_le_cross_of_local P Prod.fst Prod.snd G ha
  rw [incidence_cross_eq] at h
  have hp : (P.image Prod.fst).card ≤ P.card := card_image_le
  omega

/-- Finite actual prime-blocker incidences for positive offsets below n.
A label represents a prime no larger than the offset dividing n-d.
The finite prime list is injective for the distinct-prime interpretation. -/
def primeBlockerIncidence (n : ℕ) (S : Finset ℕ) {m : ℕ} (p : Fin m → ℕ) : Finset (ℕ × Fin m) :=
  (S ×ˢ univ).filter fun dj => 0 < dj.1 ∧ dj.1 < n ∧
    (p dj.2).Prime ∧ p dj.2 ≤ dj.1 ∧ p dj.2 ∣ n-dj.1

/-- A globally acyclic selected prime-label graph certifies a rebate on
the finite union of offsets rejected by those listed primes. No assertion
of pointwise divergence, exhaustion of all blockers, or greedy ownership. -/
theorem prime_blocker_forest_rebate (n : ℕ) (S : Finset ℕ) {m : ℕ} (p : Fin m → ℕ)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (ha : G.IsAcyclic) :
    (primeBlockerIncidence n S p).card ≥
      ((primeBlockerIncidence n S p).image Prod.fst).card +
        forestCharge (primeBlockerIncidence n S p) Prod.fst Prod.snd G := by
  exact incidence_union_add_forest_le _ G fun y _ => ha.induce _

/-- Weighted overlap control: one graph edge has three common outputs.
Its rebate is three, not one. -/
theorem three_shared_outputs_control :
    let P : Finset (Fin 3 × Fin 2) := univ
    forestCharge P Prod.fst Prod.snd (⊤ : SimpleGraph (Fin 2)) = 3 ∧
      crossDeficit P Prod.fst Prod.snd = 3 := by
  decide

/-- A graph with two triangles sharing their common edge. -/
def thetaGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm.symm := fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

instance : DecidableRel thetaGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

/-- Shared-cycle control: two overlapping triangles on one output have
five edge charges but deficit only three. Counting each edge once does
not repair the cyclic overcharge. -/
theorem theta_overlap_control :
    forestCharge (univ : Finset (Fin 4)) (fun _ => (0 : ℕ)) id thetaGraph = 5 ∧
      crossDeficit (univ : Finset (Fin 4)) (fun _ => (0 : ℕ)) id = 3 := by
  decide

/-- The prime labels 2 and 3 both reject offsets 6,12,18 at n=24.
The genuine six-incidence union bound is sharpened to the exact three offsets. -/
theorem prime_blocker_weighted_control :
    let P := primeBlockerIncidence 24 {6,12,18} (fun j : Fin 2 => j.val+2)
    P.card = 6 ∧ (P.image Prod.fst).card = 3 ∧
      forestCharge P Prod.fst Prod.snd (⊤ : SimpleGraph (Fin 2)) = 3 := by
  decide

end QuasiSidonBudget

#print axioms QuasiSidonBudget.acyclic_edge_count
#print axioms QuasiSidonBudget.forestCharge_eq_intersections
#print axioms QuasiSidonBudget.outputEdgeCount_le_excess
#print axioms QuasiSidonBudget.forestCharge_le_cross_of_local
#print axioms QuasiSidonBudget.forestCharge_le_cross
#print axioms QuasiSidonBudget.forestCharge_eq_cross_iff
#print axioms QuasiSidonBudget.incidence_cross_eq
#print axioms QuasiSidonBudget.incidence_union_add_forest_le
#print axioms QuasiSidonBudget.prime_blocker_forest_rebate
#print axioms QuasiSidonBudget.three_shared_outputs_control
#print axioms QuasiSidonBudget.theta_overlap_control
#print axioms QuasiSidonBudget.prime_blocker_weighted_control
