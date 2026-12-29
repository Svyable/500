/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual short demand witnesses transported into complete bitset rows.
Held candidate, no native frameGood assertion until integrated.
-/
import CycleNineM8T2NumericMasks
import C9Loss4ReachComplete
import C9EightTwoCensus
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every actual walk, whose vertices are encoded faithfully in the
given rows, produces a recognized row walk of its actual length. -/
theorem walk_rowWithin_native8 (g : C9Loss4.Graph) (idx : V→Nat)
    {u v : V} (w : G.Walk u v)
    (hrow : ∀ a∈w.support,∀ b∈w.support,
      G.Adj a b→(g.getD (idx a) 0).testBit (idx b)=true) :
    C9Loss4.RowWithin g (idx u) w.length (idx v) := by
  induction w with
  | nil => exact .zero
  | @cons u v a hadj p ih =>
    have htail : ∀ x∈p.support,∀ y∈p.support,
        G.Adj x y→(g.getD (idx x) 0).testBit (idx y)=true := by
      intro x hx y hy he
      exact hrow x (by simp [hx]) y (by simp [hy]) he
    have hb : (g.getD (idx u) 0).testBit (idx v)=true :=
      hrow u (by simp) v (by simp) hadj
    have hfirst : C9Loss4.RowWithin g (idx u) 1 (idx v) := .edge .zero hb
    simpa [Walk.length_cons,Nat.add_comm] using hfirst.append (ih htail)

namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Demand OK follows if the finite core rows contain the actual
cycle/spoke edges and the spoke-to-positive-child edges, *without*
any positive-positive, positive-blank or blank-blank edges. -/
theorem actual_demand_row8 (F : EightSpokeTwoContext T) (f : C9EightTwo.Frame)
    (idx : V→Nat)
    (hC : ∀ i : Fin 9,idx (T.C i)=i.val)
    (hX : ∀ i : Fin 9,idx (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val))
    (hcore : ∀ a∈T.CX9,∀ b∈T.CX9,G.Adj a b →
      ((C9EightTwo.core f).getD (idx a) 0).testBit (idx b)=true)
    (hchild : ∀ i : Fin 9,∀ z∈T.L9s,G.Adj (T.X i) z→
      ((C9EightTwo.core f).getD (idx (T.X i)) 0).testBit (idx z)=true ∧
      ((C9EightTwo.core f).getD (idx z) 0).testBit (idx (T.X i))=true)
    (i j : Fin 9) :
    ∃ k∈({i,i+1}:Set (Fin 9)),
      C9Loss4.near (C9EightTwo.core f) k.val j.val 3=true ∨
      C9Loss4.near (C9EightTwo.core f) k.val
        (C9EightTwo.spoke (C9EightTwo.rep j.val)) 3=true := by
  let g := C9EightTwo.core f
  obtain ⟨k,hk,hh⟩ := T.demand_walk_core_or_positive8 F i j
  refine ⟨k,hk,?_⟩
  have hnear : ∀ a : V,T.CoreNear9 (T.C k) a→
      C9Loss4.near g k.val (idx a) 3=true := by
    intro a ha
    obtain ⟨w,hw,hreg⟩ := ha
    have hrow := walk_rowWithin_native8 g idx w
      (fun x hx y hy he=>hcore x (hreg _ hx) y (hreg _ hy) he)
    rw [hC k] at hrow
    exact C9Loss4.near_complete g _ _ _ (hrow.pad (by omega))
  rcases hh with (h|h)|⟨y,hy,h1,h2⟩
  · exact Or.inl (by simpa [hC j] using hnear _ h)
  · exact Or.inr (by simpa [hX j] using hnear _ h)
  · have hcx := hcore (T.C k) (T.C_mem_CX9 k) (T.X k) (T.X_mem_CX9 k) (T.CX k)
    have hxy := (hchild k y hy h1).1
    have hyx := (hchild j y hy h2.symm).2
    have hrow : C9Loss4.RowWithin g (idx (T.C k)) 3 (idx (T.X j)) :=
      .edge (.edge (.edge .zero hcx) hxy) hyx
    rw [hC k,hX j] at hrow
    exact Or.inr (C9Loss4.near_complete g _ _ _ hrow)


theorem actual_demandOK8 (F : EightSpokeTwoContext T) (f : C9EightTwo.Frame)
    (idx : V→Nat)
    (hC : ∀ i : Fin 9,idx (T.C i)=i.val)
    (hX : ∀ i : Fin 9,idx (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val))
    (hcore : ∀ a∈T.CX9,∀ b∈T.CX9,G.Adj a b →
      ((C9EightTwo.core f).getD (idx a) 0).testBit (idx b)=true)
    (hchild : ∀ i : Fin 9,∀ z∈T.L9s,G.Adj (T.X i) z→
      ((C9EightTwo.core f).getD (idx (T.X i)) 0).testBit (idx z)=true ∧
      ((C9EightTwo.core f).getD (idx z) 0).testBit (idx (T.X i))=true) :
    C9EightTwo.demandOK (C9EightTwo.core f)=true := by
  let g := C9EightTwo.core f
  let rs := (List.range 17).map fun u=>C9Loss4.reach g (C9Loss4.bit u) 3
  have hr : ∀ t<17,rs.getD t 0=C9Loss4.reach g (C9Loss4.bit t) 3 := by
    intro t ht
    simp [rs,List.getD_eq_getElem?_getD,ht]
  apply List.all_eq_true.mpr
  intro i hi
  have hi9 := List.mem_range.mp hi
  have hi17 : i<17 := by omega
  have hinext : (i+1)%9<17 := by omega
  apply List.all_eq_true.mpr
  intro j hj
  have hj9 := List.mem_range.mp hj
  let I : Fin 9 := ⟨i,hi9⟩
  let J : Fin 9 := ⟨j,hj9⟩
  obtain ⟨k,hk,hreach⟩ := T.actual_demand_row8 F f idx hC hX hcore hchild I J
  change ((rs.getD i 0|||rs.getD ((i+1)%9) 0).testBit j ||
    (rs.getD i 0|||rs.getD ((i+1)%9) 0).testBit (C9EightTwo.spoke (C9EightTwo.rep j)))=true
  rw [hr i hi17,hr ((i+1)%9) hinext]
  simp only [Nat.testBit_or,Bool.or_eq_true_iff]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  rcases hk with rfl|rfl
  · rcases hreach with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases hreach with h|h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

#print axioms actual_demandOK8
#print axioms walk_rowWithin_native8
#print axioms actual_demand_row8
end Cycle9Frame
end Erdos934Subcubic
