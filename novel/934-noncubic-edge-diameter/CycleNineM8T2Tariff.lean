/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual per-cycle-edge tariff necessity from native positive-coordinate flags.
Held candidate. The remaining bit correspondence hypotheses are explicit.
-/
import CycleNineM8T2TariffFlags
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem blank_flags_zero8 (z : V) (hz : z∈T.Z9s) (i : Fin 9) :
    T.directCover9 i z=false ∧ T.thirdCover9 i z=false := by
  have hq : T.qR1 z=0 := T.Z_q0_R1 hz
  have hno : ∀ r : Fin 9,¬G.Adj (T.X r) z := by
    intro r hr
    have hm : T.X r∈G.neighborFinset z∩T.X9s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hr.symm,T.X9s_mem r⟩
    have hpos : 0<T.qR1 z := card_pos.mpr ⟨_,hm⟩
    omega
  constructor
  · cases he : T.directCover9 i z with
    | false => rfl
    | true =>
      exfalso
      rcases (T.directCover9_spec i z).mp he with ⟨r,hr,_⟩|⟨r,hr,_⟩
      · exact hno r (T.mem_directLabels9.mp hr)
      · obtain ⟨s,_,hs⟩ := T.mem_spokePathLabels9.mp hr
        exact hno s hs
  · cases he : T.thirdCover9 i z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨r,hr,_⟩ := (T.thirdCover9_spec i z).mp he
      exact hno r (T.mem_directLabels9.mp hr)

theorem foldl_add_sum8 (xs : List Nat) (n : Nat) :
    xs.foldl (·+·) n=n+xs.sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons,ih,Nat.add_assoc]

theorem sum_range_list8 (n : Nat) (f : Nat→Nat) :
    ((List.range n).map f).sum=∑ u∈Finset.range n,f u := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

theorem native_tariff_lower8 (F : EightSpokeTwoContext T) (f : C9EightTwo.Frame)
    (P : Fin (C9EightTwo.P f)↪V) (hP : univ.image P=T.L9s)
    (d : C9Loss4.Data) (i : Fin 9)
    (hq : ∀ u,d.q.getD u.val 0=T.qR1 (P u))
    (h4 : ∀ u,T.directCover9 i (P u)=true→(d.a4.getD u.val 0).testBit i.val=true)
    (h2 : ∀ u,T.thirdCover9 i (P u)=true→(d.a2.getD u.val 0).testBit i.val=true) :
    17≤C9EightTwo.tariff f d i.val := by
  classical
  let vprice := fun z : V=>T.dR1 z*((T.directCover9 i z).toNat+2*(T.thirdCover9 i z).toNat)
  have hd := T.outer9_degree_total F.cubic F.girth F.edges
  rw [F.spokes,F.direct] at hd
  change (∑ z∈T.O9s,T.dR1 z)+6*8=78+4 at hd
  have hglobal := T.outer9_boolean_global_charge F.cubic F.noFar i
  change (∑ z∈T.O9s,T.dR1 z)≤2*(∑ z∈T.O9s,T.dR1 z*(T.directCover9 i z).toNat)+
      4*(∑ z∈T.O9s,T.dR1 z*(T.thirdCover9 i z).toNat) at hglobal
  have hsum : (∑ z∈T.O9s,vprice z)=
      (∑ z∈T.O9s,T.dR1 z*(T.directCover9 i z).toNat)+
        2*(∑ z∈T.O9s,T.dR1 z*(T.thirdCover9 i z).toNat) := by
    have hp : ∀ z∈T.O9s,vprice z=T.dR1 z*(T.directCover9 i z).toNat+
        2*(T.dR1 z*(T.thirdCover9 i z).toNat) := by
      intro z hz
      unfold vprice
      rw [Nat.mul_add,Nat.mul_left_comm (T.dR1 z) 2]
    rw [sum_congr rfl hp,sum_add_distrib,←mul_sum]
  have hval : 17≤∑ z∈T.O9s,vprice z := by omega
  have hblank : (∑ z∈T.Z9s,vprice z)=0 := by
    apply sum_eq_zero
    intro z hz
    have h := T.blank_flags_zero8 z hz i
    simp [vprice,h.1,h.2]
  rw [←T.outer_partition_R1,sum_union T.outer_disjoint_R1,hblank,add_zero,←hP,sum_image] at hval
  · have hlocal : ∀ u : Fin (C9EightTwo.P f),
        vprice (P u)≤ (3-d.q.getD u.val 0)*
          ((if (d.a4.getD u.val 0).testBit i.val then 1 else 0)+
            2*(if (d.a2.getD u.val 0).testBit i.val then 1 else 0)) := by
      intro u
      have hu : P u∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
      have hdeg := F.qd3 (T.L_outer_R1 hu)
      have he : T.dR1 (P u)=3-d.q.getD u.val 0 := by rw [hq]; omega
      unfold vprice
      rw [he]
      apply Nat.mul_le_mul_left
      have b4 : (T.directCover9 i (P u)).toNat ≤ if (d.a4.getD u.val 0).testBit i.val then 1 else 0 := by
        cases h : T.directCover9 i (P u) with
        | false => simp
        | true => exact le_of_eq (ite_eq_left (h4 u h)).symm
      have b2 : (T.thirdCover9 i (P u)).toNat ≤ if (d.a2.getD u.val 0).testBit i.val then 1 else 0 := by
        cases h : T.thirdCover9 i (P u) with
        | false => simp
        | true => exact le_of_eq (ite_eq_left (h2 u h)).symm
      omega
    have hle := sum_le_sum (fun (u : Fin (C9EightTwo.P f)) (_ : u∈univ)=>hlocal u)
    have hresult : 17≤∑ u : Fin (C9EightTwo.P f),
      (3-d.q.getD u.val 0)*((if (d.a4.getD u.val 0).testBit i.val then 1 else 0)+
        2*(if (d.a2.getD u.val 0).testBit i.val then 1 else 0)) := le_trans hval hle
    unfold C9EightTwo.tariff
    rw [foldl_add_sum8,zero_add,sum_range_list8,←Fin.sum_univ_eq_sum_range]
    exact hresult
  · exact fun _ _ _ _ h=>P.injective h

#print axioms blank_flags_zero8
#print axioms native_tariff_lower8
end Cycle9Frame
end Erdos934Subcubic
