/-
Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native sorted pair census for eight-spoke/two-direct-edge frames.
Held candidate; no numeric checker or exclusion claim.
-/
import CycleNineM8T2Coordinates
import CycleNineR2FrameCensus
import C9EightTwoModel
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

def pairMask8 (e : C9Loss4.Edge) : Finset (Fin 9) := toMask9 [e.1,e.2]
def pairLabel8 (n : Nat) : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
def allPairs8 : List C9Loss4.Edge := C9Loss4.unorderedPairs C9EightTwo.reps

theorem rep_list8 : ∀ i : Fin 9,i.val∈C9EightTwo.reps ↔ i∈spokeReps9 {0} := by decide +kernel

theorem allPairs8_guard : ∀ e∈allPairs8,
    e.1<9 ∧ e.2<9 ∧ e.1<e.2 ∧
      pairLabel8 e.1∈spokeReps9 {0} ∧ pairLabel8 e.2∈spokeReps9 {0} := by
  intro e he
  have h : allPairs8.all (fun e=>decide (e.1<9 ∧ e.2<9 ∧ e.1<e.2 ∧
      pairLabel8 e.1∈spokeReps9 {0} ∧ pairLabel8 e.2∈spokeReps9 {0}))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) e he)

theorem allPairs8_mem :
    ∀ a b : Fin 9,(a.val,b.val)∈allPairs8 ↔
      a<b ∧ a∈spokeReps9 {0} ∧ b∈spokeReps9 {0} := by decide +kernel

theorem allPairs8_nodup : allPairs8.Nodup := by decide +kernel

theorem pair_comm8 : ∀ a b : Fin 9,({a,b}:Finset (Fin 9))={b,a} := by decide +kernel

theorem pairMask8_vals (a b : Fin 9) : pairMask8 (a.val,b.val)={a,b} := by
  simp [pairMask8,toMask9,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]

theorem pairLabel8_val (a : Fin 9) : pairLabel8 a.val=a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem pairMask8_injective {e f : C9Loss4.Edge} (he : e∈allPairs8)
    (hf : f∈allPairs8) (h : pairMask8 e=pairMask8 f) : e=f := by
  have he' := allPairs8_guard e he
  have hf' := allPairs8_guard f hf
  let a : Fin 9 := ⟨e.1,he'.1⟩
  let b : Fin 9 := ⟨e.2,he'.2.1⟩
  let c : Fin 9 := ⟨f.1,hf'.1⟩
  let d : Fin 9 := ⟨f.2,hf'.2.1⟩
  have hfin : ∀ a b c d : Fin 9, a<b → c<d →
      ({a,b}:Finset (Fin 9))={c,d} → a=c ∧ b=d := by decide +kernel
  have hmask : ({a,b}:Finset (Fin 9))={c,d} := by
    rw [←pairMask8_vals a b,←pairMask8_vals c d]
    exact h
  have heq := hfin a b c d he'.2.2.1 hf'.2.2.1 hmask
  exact Prod.ext (congrArg Fin.val heq.1) (congrArg Fin.val heq.2)

theorem allPairs8_mask_surjective {M : Finset (Fin 9)}
    (hcard : M.card=2) (hsub : M⊆spokeReps9 {0}) :
    ∃ e∈allPairs8,pairMask8 e=M := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  have ha := hsub (by simp : a∈({a,b}:Finset (Fin 9)))
  have hb := hsub (by simp : b∈({a,b}:Finset (Fin 9)))
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨(a.val,b.val),(allPairs8_mem a b).mpr ⟨h,ha,hb⟩,pairMask8_vals a b⟩
  · exact ⟨(b.val,a.val),(allPairs8_mem b a).mpr ⟨h,hb,ha⟩,by rw [pairMask8_vals]; exact pair_comm8 _ _⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

def numericDirect8 : List C9Loss4.Edge :=
  allPairs8.filter fun e=>decide (G.Adj (T.X (pairLabel8 e.1)) (T.X (pairLabel8 e.2)))

def numericShared8 : List C9Loss4.Edge :=
  allPairs8.filter fun e=>decide (pairMask8 e∈T.multiMasks9)

def numericFrame8 : C9EightTwo.Frame := ⟨T.numericDirect8,T.numericShared8⟩

theorem numericDirect8_mem (a b : Fin 9) :
    (a.val,b.val)∈T.numericDirect8 ↔
      (a<b ∧ a∈spokeReps9 {0} ∧ b∈spokeReps9 {0}) ∧ G.Adj (T.X a) (T.X b) := by
  simp only [numericDirect8,List.mem_filter,allPairs8_mem,decide_eq_true_eq,pairLabel8_val]

theorem numericDirect8_adj {a b : Fin 9} (ha : a∈spokeReps9 {0}) (hb : b∈spokeReps9 {0}) :
    G.Adj (T.X a) (T.X b) ↔ (a.val,b.val)∈T.numericDirect8 ∨ (b.val,a.val)∈T.numericDirect8 := by
  rw [T.numericDirect8_mem,T.numericDirect8_mem]
  constructor
  · intro h
    have hne : a≠b := fun e=>h.ne (congrArg T.X e)
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact Or.inl ⟨⟨hlt,ha,hb⟩,h⟩
    · exact Or.inr ⟨⟨hgt,hb,ha⟩,h.symm⟩
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    · exact h.symm

theorem numericShared8_image (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericShared8.toFinset.image pairMask8=T.multiMasks9 := by
  ext M
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp he)).2
  · intro hM
    have hcard := F.shared_masks8.2 M hM
    have hsub : M⊆spokeReps9 {0} := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      rw [←hD]
      intro r hr
      exact T.child_label_subset9 z hr
    obtain ⟨e,he,heq⟩ := allPairs8_mask_surjective hcard hsub
    exact mem_image.mpr ⟨e,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨he,decide_eq_true (heq.symm ▸ hM)⟩),heq⟩

theorem numericShared8_count (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericShared8.length=T.twoParent8.card := by
  have hnodup : T.numericShared8.Nodup := allPairs8_nodup.filter _
  have hcard := List.toFinset_card_of_nodup hnodup
  have himage : (T.numericShared8.toFinset.image pairMask8).card=T.numericShared8.toFinset.card := by
    apply card_image_iff.mpr
    intro e he f hf hEq
    exact pairMask8_injective (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      (List.mem_filter.mp (List.mem_toFinset.mp hf)).1 hEq
  rw [T.numericShared8_image F hD,F.shared_masks8.1,hcard] at himage
  exact himage.symm

/-- A demand path from a cycle endpoint to a core vertex either stays
in the cycle/spoke core, or uses a genuine two-parent positive child.
No PP, PB or BB edge is needed at this stage. -/
theorem demand_walk_core_or_positive8 (F : EightSpokeTwoContext T) (i j : Fin 9) :
    ∃ k∈({i,i+1}:Set (Fin 9)),
      (T.CoreNear9 (T.C k) (T.C j) ∨ T.CoreNear9 (T.C k) (T.X j)) ∨
      ∃ y∈T.L9s,G.Adj (T.X k) y ∧ G.Adj y (T.X j) := by
  by_cases h : ∃ k∈({i,i+1}:Set (Fin 9)),
      T.CoreNear9 (T.C k) (T.C j) ∨ T.CoreNear9 (T.C k) (T.X j)
  · obtain ⟨k,hk,hnear⟩ := h
    exact ⟨k,hk,Or.inl hnear⟩
  · have hfar : ∀ a∈({T.C j,T.X j}:Set V),∀ k∈({i,i+1}:Set (Fin 9)),
        ¬T.CoreNear9 (T.C k) a := by
      intro a ha k hk hnear
      apply h
      refine ⟨k,hk,?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl
      · exact Or.inl hnear
      · exact Or.inr hnear
    obtain ⟨a,ha,k,hk,y,l,hy,hax,h1,h2⟩ :=
      T.core_edge_demand9 F.noFar (T.C_mem_CX9 j) (T.X_mem_CX9 j) (T.CX j) i hfar
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    have hX : T.X l=T.X j := by
      rcases ha with ha|ha
      · exact (T.spoke9_off_cycle F.cubic F.girth l j (hax.symm.trans ha)).elim
      · exact hax.symm.trans ha
    have hyO : y∈T.O9s := mem_sdiff.mpr ⟨adj_active G h1,hy⟩
    have hyq : 0<T.qR1 y := by
      apply Finset.card_pos.mpr
      exact ⟨T.X k,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1.symm,T.X9s_mem k⟩⟩
    exact ⟨k,hk,Or.inr ⟨y,mem_filter.mpr ⟨hyO,hyq⟩,h1,hX ▸ h2⟩⟩


/-- Exactly two distinct numeric direct edges, with neither multiple
orientation nor duplicated endpoint pair counted twice. -/
theorem numericDirect8_count (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericDirect8.length=2 := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hshape⟩ := F.direct_masks8
  rw [hD] at ha hb hc hd
  have hshape' : ∀ r∈spokeReps9 {0},∀ s∈spokeReps9 {0},
      G.Adj (T.X r) (T.X s) ↔
      (r=a∧s=b) ∨ (r=b∧s=a) ∨ (r=c∧s=d) ∨ (r=d∧s=c) := by
    rw [←hD]
    exact hshape
  have hp : ({a,b}:Finset (Fin 9))≠{c,d} := by
    have hfin : ∀ a b c d : Fin 9,a≠b→c≠d→
      ({a,b}:Finset (Fin 9))={c,d}→(a=c∧b=d)∨(a=d∧b=c) := by decide +kernel
    exact fun h=>hne (hfin a b c d hab hcd h)
  have hset : T.numericDirect8.toFinset.image pairMask8={{a,b},{c,d}} := by
    ext M
    constructor
    · intro hm
      obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      have hmem := List.mem_toFinset.mp he
      have he' := allPairs8_guard e (List.mem_filter.mp hmem).1
      let r : Fin 9 := ⟨e.1,he'.1⟩
      let s : Fin 9 := ⟨e.2,he'.2.1⟩
      have hnat := (T.numericDirect8_mem r s).mp hmem
      have hs := (hshape' r hnat.1.2.1 s hnat.1.2.2).mp hnat.2
      change pairMask8 (r.val,s.val)∈_
      rw [pairMask8_vals]
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_insert.mpr (Or.inl rfl)
      · exact mem_insert.mpr (Or.inl (pair_comm8 _ _))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr rfl))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (pair_comm8 _ _)))
    · intro hm
      have hactual : ∀ r s : Fin 9,r∈spokeReps9 {0}→s∈spokeReps9 {0}→
          G.Adj (T.X r) (T.X s)→({r,s}:Finset (Fin 9))∈T.numericDirect8.toFinset.image pairMask8 := by
        intro r s hr hs hadj
        rcases (T.numericDirect8_adj hr hs).mp hadj with h|h
        · exact mem_image.mpr ⟨(r.val,s.val),List.mem_toFinset.mpr h,pairMask8_vals r s⟩
        · exact mem_image.mpr ⟨(s.val,r.val),List.mem_toFinset.mpr h,by rw [pairMask8_vals]; exact pair_comm8 _ _⟩
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · exact hactual a b ha hb ((hshape' a ha b hb).mpr (Or.inl ⟨rfl,rfl⟩))
      · exact hactual c d hc hd ((hshape' c hc d hd).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  have hnodup : T.numericDirect8.Nodup := allPairs8_nodup.filter _
  have hcard := List.toFinset_card_of_nodup hnodup
  have himage : (T.numericDirect8.toFinset.image pairMask8).card=T.numericDirect8.toFinset.card := by
    apply card_image_iff.mpr
    intro e he f hf hEq
    exact pairMask8_injective (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      (List.mem_filter.mp (List.mem_toFinset.mp hf)).1 hEq
  rw [hset,card_pair hp,hcard] at himage
  exact himage.symm

#print axioms numericDirect8_count
#print axioms allPairs8_guard
#print axioms pairMask8_injective
#print axioms numericDirect8_adj
#print axioms numericShared8_image
#print axioms numericShared8_count
#print axioms demand_walk_core_or_positive8
end Cycle9Frame
end Erdos934Subcubic
