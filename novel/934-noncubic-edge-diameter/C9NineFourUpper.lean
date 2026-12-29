/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Explicit optimistic root witnesses for the nine-spoke four-direct case.
These cover the listed frames, not all actual native graphs.
-/
module
public import C9NineFourModel
public import C9Loss4Semantics
@[expose] public section
namespace C9NineFour
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A particular mandatory edge pair certifies the finite far test. -/
theorem farKnown_of_pair (g : Graph) (es : List Edge) (e₁ e₂ : Edge)
    (hsub : List.Sublist [e₁,e₂] es)
    (ha : e₁.1<32) (hb : e₁.2<32)
    (hac : near g e₁.1 e₂.1 3=false) (had : near g e₁.1 e₂.2 3=false)
    (hbc : near g e₁.2 e₂.1 3=false) (hbd : near g e₁.2 e₂.2 3=false) :
    farKnown g es=true := by
  have hget (u : Nat) (hu : u<32) :
      ((List.range 32).map (fun v=>reach g (bit v) 3)).getD u 0=reach g (bit u) 3 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hu]
    rfl
  unfold farKnown
  apply List.any_eq_true.mpr
  refine ⟨(e₁,e₂),unorderedPairs_complete e₁ e₂ es hsub,?_⟩
  change (!( (((List.range 32).map (fun v=>reach g (bit v) 3)).getD e₁.1 0 |||
    ((List.range 32).map (fun v=>reach g (bit v) 3)).getD e₁.2 0).testBit e₂.1) &&
    !( (((List.range 32).map (fun v=>reach g (bit v) 3)).getD e₁.1 0 |||
    ((List.range 32).map (fun v=>reach g (bit v) 3)).getD e₁.2 0).testBit e₂.2))=true
  rw [hget e₁.1 ha,hget e₁.2 hb]
  simp only [near] at hac had hbc hbd
  simp [Nat.testBit_or,hac,had,hbc,hbd]

theorem rejectFrame_of_upper (f : Frame)
    (h : farKnown (frameUpper f (data f)) (baseEdges f)=true) : rejectFrame f=true := by
  simp [rejectFrame,h]

theorem upperReject0 : rejectFrame f0=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,14) (11,16)
  all_goals decide +kernel

theorem upperReject3 : rejectFrame f3=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (3,12) (7,16)
  all_goals decide +kernel

theorem upperReject7 : rejectFrame f7=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,14) (11,16)
  all_goals decide +kernel

theorem upperReject9 : rejectFrame f9=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject10 : rejectFrame f10=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (6,15)
  all_goals decide +kernel

theorem upperReject12 : rejectFrame f12=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (6,15)
  all_goals decide +kernel

theorem upperReject16 : rejectFrame f16=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (3,12) (7,16)
  all_goals decide +kernel

theorem upperReject18 : rejectFrame f18=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (14,17)
  all_goals decide +kernel

theorem upperReject19 : rejectFrame f19=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (14,17)
  all_goals decide +kernel

theorem upperReject20 : rejectFrame f20=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (14,17)
  all_goals decide +kernel

theorem upperReject22 : rejectFrame f22=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (14,17)
  all_goals decide +kernel

theorem upperReject24 : rejectFrame f24=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (2,11) (14,17)
  all_goals decide +kernel

theorem upperReject25 : rejectFrame f25=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject26 : rejectFrame f26=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject27 : rejectFrame f27=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject28 : rejectFrame f28=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject29 : rejectFrame f29=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject31 : rejectFrame f31=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject32 : rejectFrame f32=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (1,10) (13,16)
  all_goals decide +kernel

theorem upperReject34 : rejectFrame f34=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject35 : rejectFrame f35=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject37 : rejectFrame f37=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (3,12) (7,16)
  all_goals decide +kernel

theorem upperReject39 : rejectFrame f39=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject40 : rejectFrame f40=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject44 : rejectFrame f44=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject45 : rejectFrame f45=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject47 : rejectFrame f47=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject48 : rejectFrame f48=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (6,15) (9,12)
  all_goals decide +kernel

theorem upperReject49 : rejectFrame f49=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject50 : rejectFrame f50=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject51 : rejectFrame f51=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject52 : rejectFrame f52=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject54 : rejectFrame f54=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject55 : rejectFrame f55=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject57 : rejectFrame f57=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject58 : rejectFrame f58=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject60 : rejectFrame f60=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject61 : rejectFrame f61=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject63 : rejectFrame f63=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject64 : rejectFrame f64=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (0,9) (5,14)
  all_goals decide +kernel

theorem upperReject65 : rejectFrame f65=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (10,14) (12,16)
  all_goals decide +kernel

theorem upperReject66 : rejectFrame f66=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,13) (11,15)
  all_goals decide +kernel

theorem upperReject67 : rejectFrame f67=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,13) (11,15)
  all_goals decide +kernel

theorem upperReject68 : rejectFrame f68=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,13) (11,15)
  all_goals decide +kernel

theorem upperReject70 : rejectFrame f70=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,13) (11,15)
  all_goals decide +kernel

theorem upperReject72 : rejectFrame f72=true := by
  apply rejectFrame_of_upper
  apply farKnown_of_pair _ _ (9,13) (11,15)
  all_goals decide +kernel

#print axioms farKnown_of_pair
#print axioms rejectFrame_of_upper
#print axioms upperReject0
#print axioms upperReject3
#print axioms upperReject7
#print axioms upperReject9
#print axioms upperReject10
#print axioms upperReject12
#print axioms upperReject16
#print axioms upperReject18
#print axioms upperReject19
#print axioms upperReject20
#print axioms upperReject22
#print axioms upperReject24
#print axioms upperReject25
#print axioms upperReject26
#print axioms upperReject27
#print axioms upperReject28
#print axioms upperReject29
#print axioms upperReject31
#print axioms upperReject32
#print axioms upperReject34
#print axioms upperReject35
#print axioms upperReject37
#print axioms upperReject39
#print axioms upperReject40
#print axioms upperReject44
#print axioms upperReject45
#print axioms upperReject47
#print axioms upperReject48
#print axioms upperReject49
#print axioms upperReject50
#print axioms upperReject51
#print axioms upperReject52
#print axioms upperReject54
#print axioms upperReject55
#print axioms upperReject57
#print axioms upperReject58
#print axioms upperReject60
#print axioms upperReject61
#print axioms upperReject63
#print axioms upperReject64
#print axioms upperReject65
#print axioms upperReject66
#print axioms upperReject67
#print axioms upperReject68
#print axioms upperReject70
#print axioms upperReject72
end C9NineFour
