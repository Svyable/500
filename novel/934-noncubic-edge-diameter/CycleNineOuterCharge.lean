/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual short-walk classification charges each outside edge's
nine cycle-edge demands to direct labels, third outside
neighbors, or one direct-spoke link. Labels here are cycle
indices, not distinct spoke representatives.
-/
import CycleNineBlankLocal

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle9Frame
variable (T : Cycle9Frame G)

def directLabels9 (z : V) : Finset (Fin 9) :=
  univ.filter fun i=>G.Adj (T.X i) z

def spokePathLabels9 (z : V) : Finset (Fin 9) :=
  univ.filter fun i=>∃ r : Fin 9,G.Adj (T.X i) (T.X r) ∧ G.Adj (T.X r) z

def thirdNeighbors9 (u v : V) : Finset V :=
  (G.neighborFinset u∩T.O9s).erase v

theorem mem_directLabels9 {z : V} {i : Fin 9} :
    i∈T.directLabels9 z ↔ G.Adj (T.X i) z := by simp [directLabels9]

theorem mem_spokePathLabels9 {z : V} {i : Fin 9} :
    i∈T.spokePathLabels9 z ↔ ∃ r : Fin 9,G.Adj (T.X i) (T.X r) ∧ G.Adj (T.X r) z := by
  simp [spokePathLabels9]

theorem walk9_outer_two {i : Fin 9} {z : V} (hz : z∈T.O9s)
    (p : G.Walk (T.C i) z) (hp : p.length<3) : i∈T.directLabels9 z := by
  have hn := (mem_sdiff.mp hz).2
  cases p with
  | nil => exact (hn (T.C_mem_CX9 i)).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    cases p with
    | nil => exact (hn (T.C9_step_core e)).elim
    | cons e' p =>
      cases p with
      | nil =>
        rcases T.C9_next e with he|he|he
        · exact (hn (T.C9_step_core (he ▸ e'))).elim
        · exact (hn (T.C9_step_core (he ▸ e'))).elim
        · exact T.mem_directLabels9.mpr (he ▸ e')
      | cons e'' p => simp only [Walk.length_cons] at hp; omega

/-- Every short walk from cycle vertex i to an outside vertex
is paid by its own or an adjacent cycle label, a third
outside-neighbor label, or a direct spoke-spoke step. -/
theorem walk9_outer_case {i : Fin 9} {z : V} (hz : z∈T.O9s)
    (p : G.Walk (T.C i) z) (hp : p.length<4) :
    (∃ k : Fin 9,(k=i-1 ∨ k=i ∨ k=i+1) ∧ k∈T.directLabels9 z) ∨
    (∃ y∈T.O9s,G.Adj z y ∧ i∈T.directLabels9 y) ∨
    i∈T.spokePathLabels9 z := by
  have hn := (mem_sdiff.mp hz).2
  cases p with
  | nil => exact (hn (T.C_mem_CX9 i)).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.C9_next e with rfl|rfl|rfl
    · exact Or.inl ⟨i-1,Or.inl rfl,T.walk9_outer_two hz p (by omega)⟩
    · exact Or.inl ⟨i+1,Or.inr (Or.inr rfl),T.walk9_outer_two hz p (by omega)⟩
    · cases p with
      | nil => exact (hn (T.X_mem_CX9 i)).elim
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        cases p with
        | nil => exact Or.inl ⟨i,Or.inr (Or.inl rfl),T.mem_directLabels9.mpr e'⟩
        | cons e'' p =>
          cases p with
          | nil =>
            by_cases hb : b∈T.CX9
            · obtain ⟨r,hr⟩ := T.core_adj_outside9 hb hn e''
              exact Or.inr (Or.inr (T.mem_spokePathLabels9.mpr ⟨r,hr ▸ e',hr ▸ e''⟩))
            · exact Or.inr (Or.inl ⟨b,mem_sdiff.mpr ⟨adj_active G e',hb⟩,
                e''.symm,T.mem_directLabels9.mpr e'⟩)
          | cons e''' p => simp only [Walk.length_cons] at hp; omega

def slots4_9 (k : Fin 9) : Finset (Fin 9) :=
  univ.filter fun i=>k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2

def slots2_9 (k : Fin 9) : Finset (Fin 9) :=
  univ.filter fun i=>k=i ∨ k=i+1

theorem slots4_9_card : ∀ k : Fin 9,(slots4_9 k).card=4 := by decide +kernel
theorem slots2_9_card : ∀ k : Fin 9,(slots2_9 k).card=2 := by decide +kernel

theorem slots4_9_from_walk :
    ∀ i j k : Fin 9,j=i ∨ j=i+1→k=j-1 ∨ k=j ∨ k=j+1→i∈slots4_9 k := by
  decide +kernel
theorem slots2_9_from_edge :
    ∀ i j : Fin 9,j=i ∨ j=i+1→i∈slots2_9 j := by decide +kernel
theorem slots2_9_subset4 (k : Fin 9) : slots2_9 k⊆slots4_9 k := by
  intro i hi
  rcases (mem_filter.mp hi).2 with he|he
  · exact mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl he)⟩
  · exact mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr (Or.inl he))⟩

def directSlots9 (z : V) : Finset (Fin 9) := (T.directLabels9 z).biUnion slots4_9

def thirdSlots9 (u v : V) : Finset (Fin 9) :=
  (T.thirdNeighbors9 u v).biUnion fun y=>(T.directLabels9 y).biUnion slots2_9

def spokeSlots9 (z : V) : Finset (Fin 9) := (T.spokePathLabels9 z).biUnion slots2_9

theorem outer9_walk_slots {i j : Fin 9} (hij : j=i ∨ j=i+1) {u v : V}
    (hu : u∈T.O9s) (p : G.Walk (T.C j) u) (hp : p.length<4) :
    i∈T.directSlots9 u ∨ i∈T.directSlots9 v ∨ i∈T.thirdSlots9 u v ∨ i∈T.spokeSlots9 u := by
  rcases T.walk9_outer_case hu p hp with ⟨k,hk,hku⟩|⟨y,hy,hey,hjy⟩|hj
  · exact Or.inl (mem_biUnion.mpr ⟨k,hku,slots4_9_from_walk i j k hij hk⟩)
  · by_cases he : y=v
    · subst y
      exact Or.inr (Or.inl (mem_biUnion.mpr ⟨j,hjy,
        slots2_9_subset4 j (slots2_9_from_edge i j hij)⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨he,mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hey,hy⟩⟩,mem_biUnion.mpr ⟨j,hjy,
        slots2_9_from_edge i j hij⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨j,hj,slots2_9_from_edge i j hij⟩)))

theorem outer9_edge_slots (hf : ¬HasFarEdges G 4) {u v : V} (hu : u∈T.O9s)
    (hv : v∈T.O9s) (he : G.Adj u v) :
    (univ : Finset (Fin 9))⊆
      ((T.directSlots9 u∪T.directSlots9 v)∪(T.thirdSlots9 u v∪T.thirdSlots9 v u))∪
      (T.spokeSlots9 u∪T.spokeSlots9 v) := by
  intro i _
  obtain ⟨a,ha,b,hb,p,hp⟩ := near_edges G hf (T.adj i) he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  simp only [mem_union]
  rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b
  · have h := T.outer9_walk_slots (v:=v) (i:=i) (j:=i) (Or.inl rfl) hu p hp
    tauto
  · have h := T.outer9_walk_slots (v:=u) (i:=i) (j:=i) (Or.inl rfl) hv p hp
    tauto
  · have h := T.outer9_walk_slots (v:=v) (i:=i) (j:=i+1) (Or.inr rfl) hu p hp
    tauto
  · have h := T.outer9_walk_slots (v:=u) (i:=i) (j:=i+1) (Or.inr rfl) hv p hp
    tauto

/-- Site flags keep a single charge per cycle-index/site even if
several incident labels could pay the same demand. -/
def directCover9 (i : Fin 9) (z : V) : Bool :=
  decide (i∈T.directSlots9 z∪T.spokeSlots9 z)

def thirdCover9 (i : Fin 9) (z : V) : Bool :=
  decide (i∈(T.directLabels9 z).biUnion slots2_9)

theorem directCover9_spec (i : Fin 9) (z : V) :
    T.directCover9 i z=true ↔
      (∃ k∈T.directLabels9 z,k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2) ∨
      (∃ k∈T.spokePathLabels9 z,k=i ∨ k=i+1) := by
  simp [directCover9,directSlots9,spokeSlots9,slots4_9,slots2_9]

theorem thirdCover9_spec (i : Fin 9) (z : V) :
    T.thirdCover9 i z=true ↔ ∃ k∈T.directLabels9 z,k=i ∨ k=i+1 := by
  simp [thirdCover9,slots2_9]

theorem outer9_edge_flags (hf : ¬HasFarEdges G 4) {u v : V} (hu : u∈T.O9s)
    (hv : v∈T.O9s) (he : G.Adj u v) (i : Fin 9) :
    T.directCover9 i u=true ∨ T.directCover9 i v=true ∨
      (∃ y∈T.thirdNeighbors9 u v,T.thirdCover9 i y=true) ∨
      (∃ y∈T.thirdNeighbors9 v u,T.thirdCover9 i y=true) := by
  have direct : ∀ {z : V},i∈T.directSlots9 z∪T.spokeSlots9 z→T.directCover9 i z=true := by
    intro z h
    simpa only [directCover9,decide_eq_true_eq] using h
  have third : ∀ {z : V},i∈(T.directLabels9 z).biUnion slots2_9→T.thirdCover9 i z=true := by
    intro z h
    simpa only [thirdCover9,decide_eq_true_eq] using h
  have h := T.outer9_edge_slots hf hu hv he (mem_univ i)
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl (direct (mem_union.mpr (Or.inl h)))
      · exact Or.inr (Or.inl (direct (mem_union.mpr (Or.inl h))))
    · rcases mem_union.mp h with h|h
      · change i∈(T.thirdNeighbors9 u v).biUnion (fun y=>(T.directLabels9 y).biUnion slots2_9) at h
        obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp h
        exact Or.inr (Or.inr (Or.inl ⟨y,hy,third hy'⟩))
      · change i∈(T.thirdNeighbors9 v u).biUnion (fun y=>(T.directLabels9 y).biUnion slots2_9) at h
        obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp h
        exact Or.inr (Or.inr (Or.inr ⟨y,hy,third hy'⟩))
  · rcases mem_union.mp h with h|h
    · exact Or.inl (direct (mem_union.mpr (Or.inr h)))
    · exact Or.inr (Or.inl (direct (mem_union.mpr (Or.inr h))))

theorem outer9_edge_flag_charge (hf : ¬HasFarEdges G 4) {u v : V} (hu : u∈T.O9s)
    (hv : v∈T.O9s) (he : G.Adj u v) (i : Fin 9) :
    1≤(T.directCover9 i u).toNat+(T.directCover9 i v).toNat+
      (∑ y∈T.thirdNeighbors9 u v,(T.thirdCover9 i y).toNat)+
      (∑ y∈T.thirdNeighbors9 v u,(T.thirdCover9 i y).toNat) := by
  rcases T.outer9_edge_flags hf hu hv he i with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · rw [h]
    simp <;> omega
  · rw [h]
    simp <;> omega
  · have hs := single_le_sum (f:=fun y=>(T.thirdCover9 i y).toNat)
      (fun _ _=>Nat.zero_le _) hy
    rw [h] at hs
    change 1≤_ at hs
    omega
  · have hs := single_le_sum (f:=fun y=>(T.thirdCover9 i y).toNat)
      (fun _ _=>Nat.zero_le _) hy
    rw [h] at hs
    change 1≤_ at hs
    omega

theorem directSlots9_card (z : V) :
    (T.directSlots9 z).card≤4*(T.directLabels9 z).card := by
  unfold directSlots9
  have hh : ((T.directLabels9 z).biUnion slots4_9).card≤
      ∑ k∈T.directLabels9 z,(slots4_9 k).card := card_biUnion_le
  simp only [slots4_9_card,sum_const,nsmul_eq_mul] at hh
  simpa [Nat.mul_comm] using hh

theorem spokeSlots9_card (z : V) :
    (T.spokeSlots9 z).card≤2*(T.spokePathLabels9 z).card := by
  unfold spokeSlots9
  have hh : ((T.spokePathLabels9 z).biUnion slots2_9).card≤
      ∑ k∈T.spokePathLabels9 z,(slots2_9 k).card := card_biUnion_le
  simp only [slots2_9_card,sum_const,nsmul_eq_mul] at hh
  simpa [Nat.mul_comm] using hh

theorem thirdSlots9_card (u v : V) :
    (T.thirdSlots9 u v).card≤2*∑ y∈T.thirdNeighbors9 u v,(T.directLabels9 y).card := by
  unfold thirdSlots9
  have hh : ((T.thirdNeighbors9 u v).biUnion fun y=>(T.directLabels9 y).biUnion slots2_9).card≤
      ∑ y∈T.thirdNeighbors9 u v,((T.directLabels9 y).biUnion slots2_9).card := card_biUnion_le
  have hc : ∀ y∈T.thirdNeighbors9 u v,((T.directLabels9 y).biUnion slots2_9).card≤
      2*(T.directLabels9 y).card := by
    intro y _
    have hh' : ((T.directLabels9 y).biUnion slots2_9).card≤
        ∑ k∈T.directLabels9 y,(slots2_9 k).card := card_biUnion_le
    simp only [slots2_9_card,sum_const,nsmul_eq_mul] at hh'
    simpa [Nat.mul_comm] using hh'
  have hs := sum_le_sum hc
  rw [←mul_sum] at hs
  exact hh.trans hs

/-- The charge is local to an actual outside edge, with third
neighbors excluding its other endpoint. Every label is counted
with its actual cycle multiplicity and the fixed coefficients
4,2,2 are exact slot-cardinality bounds. -/
theorem outer9_edge_charge (hf : ¬HasFarEdges G 4) {u v : V} (hu : u∈T.O9s)
    (hv : v∈T.O9s) (he : G.Adj u v) :
    9≤4*((T.directLabels9 u).card+(T.directLabels9 v).card)+
      2*((∑ y∈T.thirdNeighbors9 u v,(T.directLabels9 y).card)+
         (∑ y∈T.thirdNeighbors9 v u,(T.directLabels9 y).card))+
      2*((T.spokePathLabels9 u).card+(T.spokePathLabels9 v).card) := by
  have h := card_le_card (T.outer9_edge_slots hf hu hv he)
  rw [card_univ,Fintype.card_fin] at h
  have h1 := card_union_le (T.directSlots9 u) (T.directSlots9 v)
  have h2 := card_union_le (T.thirdSlots9 u v) (T.thirdSlots9 v u)
  have h3 := card_union_le (T.spokeSlots9 u) (T.spokeSlots9 v)
  have h4 := card_union_le (T.directSlots9 u∪T.directSlots9 v) (T.thirdSlots9 u v∪T.thirdSlots9 v u)
  have h5 := card_union_le ((T.directSlots9 u∪T.directSlots9 v)∪(T.thirdSlots9 u v∪T.thirdSlots9 v u))
    (T.spokeSlots9 u∪T.spokeSlots9 v)
  have h6 := T.directSlots9_card u
  have h7 := T.directSlots9_card v
  have h8 := T.thirdSlots9_card u v
  have h9 := T.thirdSlots9_card v u
  have h10 := T.spokeSlots9_card u
  have h11 := T.spokeSlots9_card v
  omega

#print axioms walk9_outer_two
#print axioms walk9_outer_case
#print axioms slots4_9_card
#print axioms slots2_9_card
#print axioms outer9_walk_slots
#print axioms outer9_edge_slots
#print axioms directCover9_spec
#print axioms thirdCover9_spec
#print axioms outer9_edge_flags
#print axioms outer9_edge_flag_charge
#print axioms directSlots9_card
#print axioms thirdSlots9_card
#print axioms spokeSlots9_card
#print axioms outer9_edge_charge

end Cycle9Frame
end Erdos934Subcubic
