/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native dynamic positive-positive edge list for m8/t2.
Held uncompiled candidate; actual weighted tariff/arc and allowed-sublist
proofs are separate.
-/
import CycleNineM8T2Data
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem numeric_data_ell_proj8 (f : C9EightTwo.Frame) :
    (C9EightTwo.data f).ell=((C9EightTwo.parents f).map C9EightTwo.raw).map List.length := by
  simp only [C9EightTwo.data]

theorem actual_numeric_ell8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) :
    (C9EightTwo.data T.numericFrame8).ell.getD u.val 0=T.lR1 (P u) := by
  let ps := (C9EightTwo.parents T.numericFrame8).getD u.val []
  let raw := C9EightTwo.raw ps
  have hnodup : raw.Nodup := (List.nodup_range).filter _
  have hbound : ∀ v∈raw,v<9 := fun v hv=>List.mem_range.mp (List.mem_filter.mp hv).1
  have he : toMask9 raw=T.directLabels9 (P u) := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      have hv' := hbound v hv
      have hval := congrArg Fin.val he
      change v%9=i.val at hval
      rw [Nat.mod_eq_of_lt hv'] at hval
      exact (T.actual_numeric_raw_mem8 F hD P hlabels u i).mp (hval ▸ hv)
    · intro hi
      have hv := (T.actual_numeric_raw_mem8 F hD P hlabels u i).mpr hi
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i.val,hv,by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt⟩)
  have hcard := toMask9_card_of_bounded8 raw hnodup hbound
  rw [he] at hcard
  have hlt : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  rw [numeric_data_ell_proj8]
  simpa [List.getD_eq_getElem?_getD,hlt,raw,ps] using hcard.symm

def numericOuterPP8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) : List C9Loss4.Edge :=
    (C9Loss4.unorderedPairs (List.range (C9EightTwo.P T.numericFrame8))).filter fun e=>
      if h1 : e.1<C9EightTwo.P T.numericFrame8 then
        if h2 : e.2<C9EightTwo.P T.numericFrame8 then
          decide (G.Adj (P ⟨e.1,h1⟩) (P ⟨e.2,h2⟩))
        else false else false

theorem range_pairs_guard8 (n : Nat) (hn : n≤11) (e : C9Loss4.Edge)
    (he : e∈C9Loss4.unorderedPairs (List.range n)) :
    e.1<n ∧ e.2<n ∧ e.1<e.2 := by
  have h : ∀ n : Fin 12,(C9Loss4.unorderedPairs (List.range n.val)).all
      (fun e=>decide (e.1<n.val∧e.2<n.val∧e.1<e.2))=true := by decide +kernel
  let k : Fin 12 := ⟨n,by omega⟩
  exact of_decide_eq_true ((List.all_eq_true.mp (h k)) e he)

theorem range_pairs_nodup8 (n : Nat) (hn : n≤11) :
    (C9Loss4.unorderedPairs (List.range n)).Nodup := by
  have h : ∀ n : Fin 12,(C9Loss4.unorderedPairs (List.range n.val)).Nodup := by decide +kernel
  exact h ⟨n,by omega⟩

theorem range_pairs_mem8 (n : Nat) (hn : n≤11) (u v : Fin n) :
    (u.val,v.val)∈C9Loss4.unorderedPairs (List.range n) ↔ u<v := by
  have h : ∀ n : Fin 12,∀ u v : Fin n.val,
      (u.val,v.val)∈C9Loss4.unorderedPairs (List.range n.val) ↔ u<v := by decide +kernel
  exact h ⟨n,by omega⟩ u v

theorem native_pp_size8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.P T.numericFrame8≤11 := by
  have h := T.native_positive_count8 F hD
  omega

theorem numericOuterPP8_mem (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (u v : Fin (C9EightTwo.P T.numericFrame8)) :
    (u.val,v.val)∈T.numericOuterPP8 P ↔ u<v ∧ G.Adj (P u) (P v) := by
  simp only [numericOuterPP8,List.mem_filter,
    range_pairs_mem8 _ (T.native_pp_size8 F hD) u v,u.isLt,v.isLt,dite_eq_left,decide_eq_true_eq]

theorem numericOuterPP8_adj (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (u v : Fin (C9EightTwo.P T.numericFrame8)) :
    G.Adj (P u) (P v) ↔
      (u.val,v.val)∈T.numericOuterPP8 P ∨ (v.val,u.val)∈T.numericOuterPP8 P := by
  rw [T.numericOuterPP8_mem F hD,T.numericOuterPP8_mem F hD]
  constructor
  · intro h
    have hne : u≠v := fun eq=>h.ne (congrArg P eq)
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact Or.inl ⟨hh,h⟩
    · exact Or.inr ⟨hh,h.symm⟩
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    · exact h.symm

theorem numericOuterPP8_guard (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) {e : C9Loss4.Edge}
    (he : e∈T.numericOuterPP8 P) :
    e.1<C9EightTwo.P T.numericFrame8 ∧ e.2<C9EightTwo.P T.numericFrame8 ∧ e.1<e.2 :=
  range_pairs_guard8 _ (T.native_pp_size8 F hD) e (List.mem_filter.mp he).1

theorem numericOuterPP8_nodup (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) :
    (T.numericOuterPP8 P).Nodup := (range_pairs_nodup8 _ (T.native_pp_size8 F hD)).filter _

#print axioms actual_numeric_ell8
#print axioms numericOuterPP8_mem
#print axioms numericOuterPP8_adj
#print axioms numericOuterPP8_guard
#print axioms numericOuterPP8_nodup
end Cycle9Frame
end Erdos934Subcubic
