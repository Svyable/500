/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two exact arc-tiling cuts used by the seven-spoke written proof.
No graph realization theorem is asserted here.
-/
import CycleNineOuterCharge
namespace Erdos934Subcubic.Cycle9Frame
open Finset
set_option maxHeartbeats 5000000

def TightArc9 (a b c d : Fin 9) : Prop :=
  ((slots4_9 a∪slots2_9 b)∪slots2_9 c)∪slots2_9 d=univ
instance (a b c d : Fin 9) : Decidable (TightArc9 a b c d) := by
  unfold TightArc9
  infer_instance

theorem slots4_shift9 :
    ∀ i k r : Fin 9,i∈slots4_9 (k-r)↔i+r∈slots4_9 k := by
  decide +kernel
theorem slots2_shift9 :
    ∀ i k r : Fin 9,i∈slots2_9 (k-r)↔i+r∈slots2_9 k := by
  decide +kernel

theorem tightArc_shift9 {a b c d r : Fin 9} (h : TightArc9 a b c d) :
    TightArc9 (a-r) (b-r) (c-r) (d-r) := by
  unfold TightArc9 at *
  ext i
  simp only [mem_univ,iff_true,mem_union,slots4_shift9,slots2_shift9]
  have hi : i+r∈((slots4_9 a∪slots2_9 b)∪slots2_9 c)∪slots2_9 d := by rw [h]; simp
  simpa only [mem_union] using hi

theorem triple_tight_normal9 :
    ∀ b c : Fin 9,(∃ x,TightArc9 0 b c x)→(∃ y,TightArc9 b 0 c y)→
      (∃ z,TightArc9 c 0 b z)→(b=3 ∧ c=6) ∨ (b=6 ∧ c=3) := by
  decide +kernel

/-- Three equally tight single-leaf charges require equally
spaced labels, independent of the partner labels. -/
theorem triple_tight9 {a b c : Fin 9}
    (ha : ∃ x,TightArc9 a b c x) (hb : ∃ y,TightArc9 b a c y)
    (hc : ∃ z,TightArc9 c a b z) :
    (b=a+3 ∧ c=a+6) ∨ (b=a+6 ∧ c=a+3) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  have hx' := tightArc_shift9 (r:=a) hx
  have hy' := tightArc_shift9 (r:=a) hy
  have hz' := tightArc_shift9 (r:=a) hz
  rw [sub_self] at hx' hy' hz'
  rcases triple_tight_normal9 (b-a) (c-a) ⟨x-a,hx'⟩ ⟨y-a,hy'⟩ ⟨z-a,hz'⟩ with h|h
  · exact Or.inl ⟨(by decide : ∀ a b : Fin 9,b-a=3→b=a+3) a b h.1,
      (by decide : ∀ a b : Fin 9,b-a=6→b=a+6) a c h.2⟩
  · exact Or.inr ⟨(by decide : ∀ a b : Fin 9,b-a=6→b=a+6) a b h.1,
      (by decide : ∀ a b : Fin 9,b-a=3→b=a+3) a c h.2⟩

theorem paired_tight_normal9 :
    ∀ b d e : Fin 9,TightArc9 0 b d e→TightArc9 b 0 d e→
      min (d-e).val (e-d).val=2 := by decide +kernel

/-- Two tight single edges at a weight-two blank neighbor
force the double label to have cyclic separation two. -/
theorem paired_tight9 {a b d e : Fin 9}
    (ha : TightArc9 a b d e) (hb : TightArc9 b a d e) :
    min (d-e).val (e-d).val=2 := by
  have ha' := tightArc_shift9 (r:=a) ha
  have hb' := tightArc_shift9 (r:=a) hb
  rw [sub_self] at ha' hb'
  have h := paired_tight_normal9 (b-a) (d-a) (e-a) ha' hb'
  have he := (by decide : ∀ a d e : Fin 9,
    min ((d-a)-(e-a)).val ((e-a)-(d-a)).val=min (d-e).val (e-d).val) a d e
  rwa [he] at h

/-- The exact singleton alphabets of the remaining three profiles.
Profile 3 does contain an equally spaced triple, but its three
tight partners cannot all be singleton labels. -/
def m7SingletonAlphabet9 (third : Bool) : Finset (Fin 9) :=
  if third then {1,3,4,7,8} else {1,3,4,6,8}

theorem m7_singleton_partner_cut9 :
    ∀ (third : Bool) (a b c : Fin 9),
      a∈m7SingletonAlphabet9 third→b∈m7SingletonAlphabet9 third→c∈m7SingletonAlphabet9 third→
      ((b=a+3 ∧ c=a+6) ∨ (b=a+6 ∧ c=a+3))→
      ¬((∃ x∈m7SingletonAlphabet9 third,TightArc9 a b c x) ∧
        (∃ y∈m7SingletonAlphabet9 third,TightArc9 b a c y) ∧
        (∃ z∈m7SingletonAlphabet9 third,TightArc9 c a b z)) := by
  decide +kernel

theorem m7_singleton_triple_cut9 (third : Bool) {a b c : Fin 9}
    (ha : a∈m7SingletonAlphabet9 third) (hb : b∈m7SingletonAlphabet9 third)
    (hc : c∈m7SingletonAlphabet9 third) :
    ¬((∃ x∈m7SingletonAlphabet9 third,TightArc9 a b c x) ∧
      (∃ y∈m7SingletonAlphabet9 third,TightArc9 b a c y) ∧
      (∃ z∈m7SingletonAlphabet9 third,TightArc9 c a b z)) := by
  rintro ⟨⟨x,hxS,hx⟩,⟨y,hyS,hy⟩,⟨z,hzS,hz⟩⟩
  exact m7_singleton_partner_cut9 third a b c ha hb hc
    (triple_tight9 ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩)
    ⟨⟨x,hxS,hx⟩,⟨y,hyS,hy⟩,⟨z,hzS,hz⟩⟩

#print axioms m7_singleton_partner_cut9
#print axioms m7_singleton_triple_cut9
#print axioms slots4_shift9
#print axioms slots2_shift9
#print axioms tightArc_shift9
#print axioms triple_tight9
#print axioms paired_tight9
end Erdos934Subcubic.Cycle9Frame
