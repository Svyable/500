/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native prefix safety from actual girth-six for direct and positive core edges.
Held uncompiled. Prefix rows, image uniqueness and region disjointness
are explicit so no unverified no-short-cycle test is assumed.
-/
import CycleNineM8T2ForwardRows
import C9Loss4NativePrefix
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

/-- A numeric row formed from a finite edge subset contains no edges
beyond that subset. Used for actual girth checks before insertion. -/
theorem native_row_from_edges8 (es : List C9Loss4.Edge) (a b : Nat)
    (hvalid : ∀ e∈es,e.1<32 ∧ e.2<32 ∧ e.1≠e.2)
    (h : ((C9Loss4.addEdges (List.replicate 32 0) es).getD a 0).testBit b=true) :
    ∃ e∈es,(a=e.1∧b=e.2)∨(a=e.2∧b=e.1) := by
  have hh := (C9Loss4.row_addEdges_iff _ _ a b (by simpa using hvalid)).mp h
  rcases hh with hh|hh
  · have hr : ∀ n i : Nat, (List.replicate n (0:Nat)).getD i 0 = 0 := by
      intro n i
      induction i generalizing n with
      | zero => cases n <;> rfl
      | succ i ih =>
        cases n with
        | zero => rfl
        | succ n =>
          change (List.replicate n (0:Nat)).getD i 0 = 0
          exact ih n
    rw [hr] at hh
    simp at hh
  · exact hh

/-- General native girth-safe insertion from two disjoint edge lists.
This adapts the already-replayed prefix theorem to arbitrary lengths. -/
theorem native_safe_append8
    (F : EightSpokeTwoContext T) (lab : Nat→V) (old new : List C9Loss4.Edge)
    (hvalid : ∀ e∈old++new,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 ∧ G.Adj (lab e.1) (lab e.2))
    (hnodup : (new.map (C9Loss4Native.edgeImage lab)).Nodup)
    (hdis : ∀ e∈old,C9Loss4Native.edgeImage lab e∉new.map (C9Loss4Native.edgeImage lab)) :
    C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) old) new=
      some (C9Loss4.addEdges (C9Loss4.addEdges (List.replicate 32 0) old) new) := by
  let g := C9Loss4.addEdges (List.replicate 32 0) old
  have hlen : g.length=32 := by rw [C9Loss4.length_addEdges]; simp
  apply C9Loss4Native.safeEdges_native G lab g F.girth new
  · intro e he
    rw [hlen]
    exact hvalid e (List.mem_append.mpr (Or.inr he))
  · exact hnodup
  · intro a b h
    obtain ⟨e,he,hh⟩ := native_row_from_edges8 old a b
      (fun e he=>⟨(hvalid e (List.mem_append.mpr (Or.inl he))).1,
        (hvalid e (List.mem_append.mpr (Or.inl he))).2.1,
        (hvalid e (List.mem_append.mpr (Or.inl he))).2.2.1⟩) h
    have hadj := (hvalid e (List.mem_append.mpr (Or.inl he))).2.2.2
    have hnot := hdis e he
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hadj,hnot⟩
    · refine ⟨hadj.symm,?_⟩
      simpa [C9Loss4Native.edgeImage,Sym2.eq_swap] using hnot

/-- Actual candidate direct edge has no short route in the cycle-spoke
core, because the old edge list excludes its actual unordered edge. -/
theorem native_near_direct_false8 (F : EightSpokeTwoContext T) (lab : Nat→V)
    (old : List C9Loss4.Edge) (u v : Nat)
    (hvalid : ∀ e∈old,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 ∧ G.Adj (lab e.1) (lab e.2))
    (he : G.Adj (lab u) (lab v))
    (hdis : ∀ e∈old,C9Loss4Native.edgeImage lab e≠C9Loss4Native.edgeImage lab (u,v)) :
    C9Loss4.near (C9Loss4.addEdges (List.replicate 32 0) old) u v 4=false := by
  let g := C9Loss4.addEdges (List.replicate 32 0) old
  cases hnear : C9Loss4.near g u v 4 with
  | false => rfl
  | true =>
    exfalso
    apply C9Loss4Native.rowWithin_excluded_edge G lab g F.girth he ?_
      (C9Loss4.near_sound g u v 4 hnear)
    intro a b hh
    obtain ⟨e,he',h'⟩ := native_row_from_edges8 old a b
      (fun e he=>⟨(hvalid e he).1,(hvalid e he).2.1,(hvalid e he).2.2.1⟩) hh
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(hvalid e he').2.2.2,hdis e he'⟩
    · refine ⟨(hvalid e he').2.2.2.symm,?_⟩
      simpa [C9Loss4Native.edgeImage,Sym2.eq_swap] using hdis e he'

#print axioms native_row_from_edges8
#print axioms native_safe_append8
#print axioms native_near_direct_false8
end Cycle9Frame
end Erdos934Subcubic
