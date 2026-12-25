/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeOppositeCap

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TubeFrame
variable (T : TubeFrame G)


/-- A six-entry sum is reduced in pure Nat coordinates, before
substituting any graph-dependent cardinality. -/
theorem sum_fin6_nat (f : Fin 6→ℕ) : (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [show (univ:Finset (Fin 6))={0,1,2,3,4,5} by decide,
    sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),
    sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),
    sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),
    sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),
    sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),sum_singleton]
  omega

private theorem paired_sum (a b c M : ℕ) (h : a+b+c+a+b+c=M) :
    2*(a+b+c)=M := by omega

private theorem half_bound (a M : ℕ) (h : 2*a=M) (hM : M≤4) :
    a≤2 := by omega

/-- Transport all actual per-branch counts into the unique scalar
ledger: no matching edge survives and each opposite type/parity is
represented exactly twice. -/
theorem actual_label_ledger (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    T.Ms=∅ ∧ T.SameTwos=∅ ∧
      (∀ i,(T.OppSet i).card=2) ∧ (∀ p,(T.ParitySet p).card=2) := by
  classical
  have hprof := T.actual_outer_profile hc hfar hg hm
  have ha := T.AM_total
  have ha0 : (T.AM 0).card=(T.AM 3).card := T.AM_opposite hg 0
  have ha1 : (T.AM 1).card=(T.AM 4).card := T.AM_opposite hg 1
  have ha2 : (T.AM 2).card=(T.AM 5).card := T.AM_opposite hg 2
  have hx0 : (T.OppSet 0).card=(T.OppSet 3).card := T.opp_count_opposite 0
  have hx1 : (T.OppSet 1).card=(T.OppSet 4).card := T.opp_count_opposite 1
  have hx2 : (T.OppSet 2).card=(T.OppSet 5).card := T.opp_count_opposite 2
  rw [sum_fin6_nat,←ha0,←ha1,←ha2] at ha
  have hat := paired_sum _ _ _ _ ha
  have he := half_bound _ _ hat hprof.1
  have ht := T.parity_count_total hc hfar hg hm
  have htot : (T.ParitySet 0).card+(T.ParitySet 1).card+
      2*((T.AM 0).card+(T.AM 1).card+(T.AM 2).card)=4 := by
    rw [ht,hat]
    exact hprof.2.2.2
  have hrow : ∀ i,(T.AM i).card+(T.OppSet i).card+
      (T.SameSet i).card+(T.ParitySet (branchParity i)).card=4 := by
    intro i
    have h1 := T.label_branch_count hc hg i
    rw [T.label_count_split hc hfar hg hm i] at h1
    simpa only [Nat.add_assoc] using h1
  have h0 : (T.AM 0).card+(T.OppSet 0).card+(T.SameSet 0).card+(T.ParitySet 0).card=4 := hrow 0
  have h1 : (T.AM 1).card+(T.OppSet 1).card+(T.SameSet 1).card+(T.ParitySet 1).card=4 := hrow 1
  have h2 : (T.AM 2).card+(T.OppSet 2).card+(T.SameSet 2).card+(T.ParitySet 0).card=4 := hrow 2
  have h3 : (T.AM 3).card+(T.OppSet 3).card+(T.SameSet 3).card+(T.ParitySet 1).card=4 := hrow 3
  have h4 : (T.AM 4).card+(T.OppSet 4).card+(T.SameSet 4).card+(T.ParitySet 0).card=4 := hrow 4
  have h5 : (T.AM 5).card+(T.OppSet 5).card+(T.SameSet 5).card+(T.ParitySet 1).card=4 := hrow 5
  rw [←ha0,←hx0] at h3
  rw [←ha1,←hx1] at h4
  rw [←ha2,←hx2] at h5
  have hs0 := T.same_count_matched hc hfar hg 0
  have hs1 := T.same_count_matched hc hfar hg 1
  have hs2 := T.same_count_matched hc hfar hg 2
  have hs3 := T.same_count_matched hc hfar hg 3
  have hs4 := T.same_count_matched hc hfar hg 4
  have hs5 := T.same_count_matched hc hfar hg 5
  rw [←ha0] at hs3
  rw [←ha1] at hs4
  rw [←ha2] at hs5
  have ho0 : (T.SameSet 0).card≤(T.SameSet 2).card+(T.SameSet 4).card := T.same_count_other 0
  have ho1 : (T.SameSet 1).card≤(T.SameSet 3).card+(T.SameSet 5).card := T.same_count_other 1
  have ho2 : (T.SameSet 2).card≤(T.SameSet 4).card+(T.SameSet 0).card := T.same_count_other 2
  have ho3 : (T.SameSet 3).card≤(T.SameSet 5).card+(T.SameSet 1).card := T.same_count_other 3
  have ho4 : (T.SameSet 4).card≤(T.SameSet 0).card+(T.SameSet 2).card := T.same_count_other 4
  have ho5 : (T.SameSet 5).card≤(T.SameSet 1).card+(T.SameSet 3).card := T.same_count_other 5
  have hh := unique_label_ledger (T.AM 0).card (T.AM 1).card (T.AM 2).card
    (T.OppSet 0).card (T.OppSet 1).card (T.OppSet 2).card
    (T.SameSet 0).card (T.SameSet 1).card (T.SameSet 2).card
    (T.SameSet 3).card (T.SameSet 4).card (T.SameSet 5).card
    (T.ParitySet 0).card (T.ParitySet 1).card
    he htot h0 h1 h2 h3 h4 h5
    ⟨hs0,ho0.trans (Nat.add_le_add hs2 hs4)⟩
    ⟨hs1,ho1.trans (Nat.add_le_add hs3 hs5)⟩
    ⟨hs2,ho2.trans (Nat.add_le_add hs4 hs0)⟩
    ⟨hs3,ho3.trans (Nat.add_le_add hs5 hs1)⟩
    ⟨hs4,ho4.trans (Nat.add_le_add hs0 hs2)⟩
    ⟨hs5,ho5.trans (Nat.add_le_add hs1 hs3)⟩
    (T.opposite_count_cap hg 0) (T.opposite_count_cap hg 1) (T.opposite_count_cap hg 2)
  obtain ⟨a0,a1,a2,x0,x1,x2,s0,s1,s2,s3,s4,s5,t0,t1⟩ := hh
  have hM : T.Ms.card=0 := by
    rw [←hat,a0,a1,a2]
  have hSame : T.SameTwos=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz0 := (mem_filter.mp (mem_filter.mp hz).1).1
    obtain ⟨i,hi⟩ := card_pos.mp (T.outside_labels_nonempty hc hfar hg hz0)
    have hh : z∈T.SameSet i := mem_filter.mpr ⟨hz,hi⟩
    have hpos := card_pos.mpr ⟨z,hh⟩
    fin_cases i
    · exact (Nat.lt_irrefl 0) (s0 ▸ hpos)
    · exact (Nat.lt_irrefl 0) (s1 ▸ hpos)
    · exact (Nat.lt_irrefl 0) (s2 ▸ hpos)
    · exact (Nat.lt_irrefl 0) (s3 ▸ hpos)
    · exact (Nat.lt_irrefl 0) (s4 ▸ hpos)
    · exact (Nat.lt_irrefl 0) (s5 ▸ hpos)
  refine ⟨card_eq_zero.mp hM,hSame,?_,?_⟩
  · intro i
    fin_cases i
    · exact x0
    · exact x1
    · exact x2
    · exact hx0.symm.trans x0
    · exact hx1.symm.trans x1
    · exact hx2.symm.trans x2
  · intro p
    fin_cases p
    · exact t0
    · exact t1

end TubeFrame

#print axioms TubeFrame.actual_label_ledger
end Erdos934Subcubic
