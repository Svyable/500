/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Native outer-edge arc necessity, parametrized by exact coordinate
raw-mask and positive-neighbor correspondences.
-/
import C9Loss4Semantics
import CycleNineM7LabelTypes

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def Raw4Hit9 (i : Fin 9) (z : V) : Prop :=
  ∃ k∈T.directLabels9 z,k=i-1 ∨ k=i ∨ k=i+1 ∨ k=i+2

def Raw2Hit9 (i : Fin 9) (z : V) : Prop :=
  ∃ k∈T.directLabels9 z,k=i ∨ k=i+1

theorem directCover_raw_only9
    (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (i : Fin 9) (z : V) :
    T.directCover9 i z=true ↔ T.Raw4Hit9 i z := by
  have hz : T.spokePathLabels9 z=∅ :=
    card_eq_zero.mp (T.no_direct_path_zero9 ht z)
  rw [T.directCover9_spec,hz]
  simp [Raw4Hit9]

theorem thirdCover_raw_only9 (i : Fin 9) (z : V) :
    T.thirdCover9 i z=true ↔ T.Raw2Hit9 i z :=
  T.thirdCover9_spec i z

theorem native_outer_edge_raw9
    (hf : ¬HasFarEdges G 4) (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    {u v : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v) (i : Fin 9) :
    T.Raw4Hit9 i u ∨ T.Raw4Hit9 i v ∨
      (∃ y∈T.thirdNeighbors9 u v,T.Raw2Hit9 i y) ∨
      (∃ y∈T.thirdNeighbors9 v u,T.Raw2Hit9 i y) := by
  have h := T.outer9_edge_flags hf hu hv he i
  simp_rw [T.directCover_raw_only9 ht,T.thirdCover_raw_only9] at h
  exact h

/-- Only positive raw-label neighbors need to be included in the
neighbor lists; omitted blank neighbors cannot carry a third-arc flag.
This same native lemma applies to PP, PB, and BB edges. -/
theorem native_outer_edge_arc_bits9
    (hf : ¬HasFarEdges G 4) (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (lab : Nat → V) (N : Nat → List Nat) (a2 a4 : List Nat)
    (h4 : ∀ j i, T.Raw4Hit9 i (lab j) → (a4.getD j 0).testBit i.val=true)
    (h2 : ∀ j i, T.Raw2Hit9 i (lab j) → (a2.getD j 0).testBit i.val=true)
    (hN : ∀ j i y, y∈G.neighborFinset (lab j)∩T.O9s →
      T.Raw2Hit9 i y → ∃ k∈N j,lab k=y)
    (hUnion : ∀ (l : List Nat) (k i : Nat),k∈l →
      (a2.getD k 0).testBit i=true → (C9Loss4.unionAt a2 l).testBit i=true)
    {u v : Nat} (hu : lab u∈T.O9s) (hv : lab v∈T.O9s) (he : G.Adj (lab u) (lab v))
    (i : Fin 9) :
    (a4.getD u 0 ||| a4.getD v 0 |||
      C9Loss4.unionAt a2
        (C9Loss4.removeLabel (N u) v ++ C9Loss4.removeLabel (N v) u)).testBit i.val=true := by
  rcases T.native_outer_edge_raw9 hf ht hu hv he i with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · simp only [Nat.testBit_or,h4 u i h,Bool.true_or]
  · simp only [Nat.testBit_or,h4 v i h,Bool.or_true,Bool.true_or]
  · have hy' := mem_erase.mp hy
    obtain ⟨k,hk,hky⟩ := hN u i y hy'.2 h
    have hkne : k≠v := by
      intro heq
      subst k
      exact hy'.1 hky.symm
    have hkm : k∈C9Loss4.removeLabel (N u) v :=
      List.mem_filter.mpr ⟨hk,by simpa using hkne⟩
    have ham : k∈C9Loss4.removeLabel (N u) v ++ C9Loss4.removeLabel (N v) u := List.mem_append.mpr (Or.inl hkm)
    have hbit := hUnion _ k i.val ham (h2 k i (hky.symm ▸ h))
    simp only [Nat.testBit_or,hbit,Bool.or_true]
  · have hy' := mem_erase.mp hy
    obtain ⟨k,hk,hky⟩ := hN v i y hy'.2 h
    have hkne : k≠u := by
      intro heq
      subst k
      exact hy'.1 hky.symm
    have hkm : k∈C9Loss4.removeLabel (N v) u :=
      List.mem_filter.mpr ⟨hk,by simpa using hkne⟩
    have ham : k∈C9Loss4.removeLabel (N u) v ++ C9Loss4.removeLabel (N v) u := List.mem_append.mpr (Or.inr hkm)
    have hbit := hUnion _ k i.val ham (h2 k i (hky.symm ▸ h))
    simp only [Nat.testBit_or,hbit,Bool.or_true]

#print axioms directCover_raw_only9
#print axioms thirdCover_raw_only9
#print axioms native_outer_edge_raw9
#print axioms native_outer_edge_arc_bits9
end Cycle9Frame
end Erdos934Subcubic
