/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held integration candidate. Await prerequisite exact-head verification.
-/
module
public import CycleNineR2Coordinates
public import CycleNineR2MaskTransport
public import C9Loss4Finite
@[expose] public section
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

def toMask9 (xs : List Nat) : Finset (Fin 9) :=
  (xs.map fun x=>⟨x%9,Nat.mod_lt _ (by decide)⟩).toFinset
def frameDouble9 (f : C9Loss4.Frame) : Finset (Fin 9) := toMask9 f.double
def frameMasks9 (f : C9Loss4.Frame) : Finset (Finset (Fin 9)) :=
  (f.shared.map toMask9).toFinset
def frameParents9 (f : C9Loss4.Frame) : List (Finset (Fin 9)) :=
  (C9Loss4.parents f).map toMask9
def frameMatches9 (D : Finset (Fin 9)) (a b c d : Fin 9) (f : C9Loss4.Frame) : Bool :=
  decide (frameDouble9 f=D ∧ frameMasks9 f={{a,b},{c,d}})
theorem match_table01 : ∀ a b c d : Fin 9, maskFrameCode9 a b c d∈maskTable9 {0,1} →
    C9Loss4.residualFrames.any (frameMatches9 {0,1} a b c d)=true := by decide +kernel
theorem match_table02 : ∀ a b c d : Fin 9, maskFrameCode9 a b c d∈maskTable9 {0,2} →
    C9Loss4.residualFrames.any (frameMatches9 {0,2} a b c d)=true := by decide +kernel
theorem match_table03 : ∀ a b c d : Fin 9, maskFrameCode9 a b c d∈maskTable9 {0,3} →
    C9Loss4.residualFrames.any (frameMatches9 {0,3} a b c d)=true := by decide +kernel

theorem table_matches_frame9 (D : Finset (Fin 9))
    (hD : D={0,1} ∨ D={0,2} ∨ D={0,3}) (a b c d : Fin 9)
    (hm : maskFrameCode9 a b c d∈maskTable9 D) :
    ∃ f∈C9Loss4.residualFrames,frameDouble9 f=D ∧ frameMasks9 f={{a,b},{c,d}} := by
  have h : C9Loss4.residualFrames.any (frameMatches9 D a b c d)=true := by
    rcases hD with rfl|rfl|rfl
    · exact match_table01 a b c d hm
    · exact match_table02 a b c d hm
    · exact match_table03 a b c d hm
  obtain ⟨f,hf,he⟩ := List.any_eq_true.mp h
  exact ⟨f,hf,of_decide_eq_true he⟩

def frameMaskCount9 (D : Finset (Fin 9)) (A : Finset (Finset (Fin 9))) (M : Finset (Fin 9)) : Nat :=
  (if M∈A then 1 else 0)+
    ∑ r∈spokeReps9 D,if M={r} then
      3-(maskFiber9 D r).card-(A.filter fun L=>r∈L).card else 0

theorem residual_frame_census9 (f : C9Loss4.Frame) (hf : f ∈ C9Loss4.residualFrames) :
    ∀ M : Finset (Fin 9),
      (frameParents9 f).count M=frameMaskCount9 (frameDouble9 f) (frameMasks9 f) M := by
  simp only [C9Loss4.residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst f; decide +kernel)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)
namespace R2EdgeContext
variable {T} (F : T.R2EdgeContext)
include F

theorem native_single_slot9 {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    (T.singletonChildren9 r).card=
      3-(maskFiber9 T.DoubleSet r).card-(T.multiMasks9.filter fun L=>r∈L).card := by
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have ht := F.case_data.1
  have hd0 : degIn G T.X9s (T.X r)=0 := by
    have h := single_le_sum (f:=degIn G T.X9s) (fun _ _=>Nat.zero_le _) (T.X9s_mem r)
    omega
  rw [hd0,zero_add] at hp
  have hfiber := T.rawFiber9_card F.cubic F.girth (T.X9s_mem r)
  rw [T.maskFiber_actual9 F.cubic F.girth hr] at hfiber
  change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
  omega

theorem native_multi_census9 {M : Finset (Fin 9)} (hM : M∈T.multiMasks9) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card=1 := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hM
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have hMcard : 2≤M.card := by rw [←he]; exact (mem_filter.mp hz).2
  have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
  change (T.childLabels9 z).card=T.qR1 z at hq
  rw [he] at hq
  have hzL : z∈T.L9s := mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩
  have hset : (T.L9s.filter fun y=>T.childLabels9 y=M)={z} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyL,hyM⟩ := mem_filter.mp hy
      have hyO := T.L_outer_R1 hyL
      have hyC : y∈T.multiChildren9 := mem_filter.mpr ⟨hyO,by rw [hyM]; exact hMcard⟩
      exact mem_singleton.mpr (T.multi_label_injective9 F.cubic F.girth hyC hz (hyM.trans he.symm))
    · intro hy
      rw [mem_singleton] at hy
      subst y
      exact mem_filter.mpr ⟨hzL,he⟩
  rw [hset,card_singleton]

theorem native_single_census9 (r : Fin 9) :
    (T.L9s.filter fun z=>T.childLabels9 z={r})=T.singletonChildren9 r := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨T.L_outer_R1 hzL,hzM⟩
  · intro hz
    obtain ⟨hzO,hzM⟩ := mem_filter.mp hz
    have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
    rw [hzM,card_singleton] at hq
    change 1=T.qR1 z at hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩,hzM⟩

theorem native_census9 (M : Finset (Fin 9)) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card =
      frameMaskCount9 T.DoubleSet T.multiMasks9 M := by
  classical
  unfold frameMaskCount9
  by_cases hM : M∈T.multiMasks9
  · have hMcard : 2≤M.card := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      exact (mem_filter.mp hz).2
    have hsum : (∑ r∈spokeReps9 T.DoubleSet,if M={r} then
      3-(maskFiber9 T.DoubleSet r).card-(T.multiMasks9.filter fun L=>r∈L).card else 0)=0 := by
      apply sum_eq_zero
      intro r hr
      have hn : M≠{r} := by intro hh; rw [hh,card_singleton] at hMcard; omega
      simp [hn]
    rw [F.native_multi_census9 hM,ite_eq_left hM,hsum,add_zero]
  · by_cases hsingle : ∃ r∈spokeReps9 T.DoubleSet,M={r}
    · obtain ⟨r,hr,rfl⟩ := hsingle
      rw [F.native_single_census9 r,F.native_single_slot9 hr,ite_eq_right hM,zero_add]
      rw [sum_eq_single r]
      · simp
      · intro s hs hne
        have hneq : ({r}:Finset (Fin 9))≠{s} := by
          intro h
          exact hne (singleton_inj.mp h).symm
        simp [hneq]
      · exact fun hn=>(hn hr).elim
    · have hset : (T.L9s.filter fun z=>T.childLabels9 z=M)=∅ := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
          have hzO := T.L_outer_R1 hzL
          have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
          change (T.childLabels9 z).card=T.qR1 z at hq
          have hpos := T.L_qpos_R1 hzL
          have hcap := F.qcap hzO
          have hcase : M.card=1 ∨ M.card=2 := by rw [hzM] at hq; omega
          rcases hcase with h1|h2
          · obtain ⟨r,hr⟩ := card_eq_one.mp h1
            have hmem : r∈T.childLabels9 z := by rw [hzM,hr]; simp
            exact (hsingle ⟨r,T.child_label_subset9 z hmem,hr⟩).elim
          · have hzC : z∈T.multiChildren9 := mem_filter.mpr ⟨hzO,by rw [hzM,h2]⟩
            exact (hM (mem_image.mpr ⟨z,hzC,hzM⟩)).elim
        · intro hz
          simp at hz
      have hsum : (∑ r∈spokeReps9 T.DoubleSet,if M={r} then
          3-(maskFiber9 T.DoubleSet r).card-(T.multiMasks9.filter fun L=>r∈L).card else 0)=0 := by
        apply sum_eq_zero
        intro r hr
        have hn : M≠{r} := fun he=>hsingle ⟨r,hr,he⟩
        simp [hn]
      rw [hset,card_empty,ite_eq_right hM,hsum,add_zero]

theorem actual_positive_frame9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames)
    (hD : frameDouble9 f=T.DoubleSet) (hM : frameMasks9 f=T.multiMasks9) :
    ∃ xs : List V,xs.length=10 ∧ xs.Nodup ∧ xs.toFinset=T.L9s ∧
      xs.map T.childLabels9=frameParents9 f := by
  apply R2EdgeContext.actual_positive_order T F (frameParents9 f)
  intro L
  rw [residual_frame_census9 f hf L,hD,hM,F.native_census9 L]
end R2EdgeContext
#print axioms table_matches_frame9
#print axioms residual_frame_census9
#print axioms R2EdgeContext.native_single_slot9
#print axioms R2EdgeContext.native_multi_census9
#print axioms R2EdgeContext.native_census9
#print axioms R2EdgeContext.actual_positive_frame9
end Cycle9Frame
end Erdos934Subcubic
