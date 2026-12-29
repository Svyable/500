/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Witnessed budget-free PP prefix checker, with a complete static
capacity-selection test at each final state. -/
module
public import C9CollisionSearch
public import C9NineThreeFinal
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev ThreeReq := Edge×Edge

def mandatory (f : C9NineThree.Frame) : List Edge :=
  C9NineThree.baseEdges f ++ C9NineThree.positiveEdges f

def threeParentTouches (f : C9NineThree.Frame) (u : Nat) (a : Edge) : Bool :=
  ((C9NineThree.parents f).getD u []).any (fun i=>9+i==a.1||9+i==a.2)

def threeCrossesDemand (f : C9NineThree.Frame) (a b e : Edge) : Bool :=
  (threeParentTouches f e.1 a && threeParentTouches f e.2 b) ||
  (threeParentTouches f e.2 a && threeParentTouches f e.1 b)

def threeCoreFar (g : Graph) (a b : Edge) : Bool :=
  !near g a.1 b.1 3 && !near g a.1 b.2 3 &&
  !near g a.2 b.1 3 && !near g a.2 b.2 3

def threeReqValid (f : C9NineThree.Frame) (r : ThreeReq) : Bool :=
  (C9NineThree.baseEdges f).contains r.1 &&
  (C9NineThree.baseEdges f).contains r.2 &&
  threeCoreFar (C9NineThree.core f) r.1 r.2

def threeReqMet (f : C9NineThree.Frame) (pp : List Edge) (r : ThreeReq) : Bool :=
  pp.any (threeCrossesDemand f r.1 r.2)

inductive FinalReason where
  | arcFail (e : Edge)
  | localFail (u : Nat)
  | cardFail
  | capacityFail

def threeLocalAt (f : C9NineThree.Frame) (d : Data) (p : PPData) (u : Nat) : Bool :=
  let rows := (List.range 4).flatMap (C9NineThree.crossDomain f d p)
  let r := p.rem.getD u 0
  let eligible := rows.filter (fun s=>s.contains u)
  if r=0 then true else if r=1 then !eligible.isEmpty else
    if r=2 then eligible.any (fun a=>eligible.any (fun b=>
      (removeLabel a u).all (fun v=>!(removeLabel b u).contains v)))
    else false

def reasonBad (f : C9NineThree.Frame) (d : Data) (p : PPData) : FinalReason→Bool
  | .arcFail e => p.pp.contains e && !ppCover d p.pp e
  | .localFail u => decide (u<C9NineThree.P f) && !threeLocalAt f d p u
  | .cardFail => !decide (9≤p.pp.length+3*(C9NineThree.Z f-2))
  | .capacityFail => !C9NineThree.survivesBB f d p

theorem reasonBad_false (f : C9NineThree.Frame) (d : Data) (p : PPData)
    (h : C9NineThree.finalOK f d p=true) (r : FinalReason) :
    reasonBad f d p r=false := by
  have hparts : (p.pp.all (ppCover d p.pp)=true) ∧
      C9NineThree.localCrossOK f d p=true ∧
      decide (9≤p.pp.length+3*(C9NineThree.Z f-2))=true ∧
      C9NineThree.survivesBB f d p=true := by
    simpa [C9NineThree.finalOK,and_assoc,Bool.and_eq_true] using h
  cases r with
  | arcFail e =>
    by_cases he : e∈p.pp
    · have ht := List.all_eq_true.mp hparts.1 e he
      simp [reasonBad,ht]
    · have hn : p.pp.contains e=false := by
        cases h : p.pp.contains e
        · rfl
        · exact False.elim (he (List.contains_iff_mem.mp h))
      simp [reasonBad,hn]
  | localFail u =>
    by_cases hu : u<C9NineThree.P f
    · have ht := hparts.2.1
      change (List.range (C9NineThree.P f)).all (threeLocalAt f d p)=true at ht
      have hc := List.all_eq_true.mp ht u (List.mem_range.mpr hu)
      simp [reasonBad,hc]
    · simp [reasonBad,hu]
  | cardFail => simp [reasonBad,hparts.2.2.1]
  | capacityFail => simp [reasonBad,hparts.2.2.2]

inductive ThreeRejectTree where
  | collision (root : Edge)
  | demand (r : ThreeReq)
  | leaf (reason : FinalReason)
  | skip (c : ThreeRejectTree)
  | fork (left right : ThreeRejectTree)

def checkThreeTree (f : C9NineThree.Frame) (d : Data) (reqs : List ThreeReq) :
    ThreeRejectTree→List Edge→Prefix→Bool
  | .collision root,_,s => (mandatory f).contains root && edgeCollision s.g root
  | .demand r,es,s => reqs.contains r && !threeReqMet f (s.pp++es) r
  | .leaf r,es,s => es.isEmpty && reasonBad f d (asPPData (C9NineThree.P f) 18 d s) r
  | .skip c,e::es,s => (grow 18 d s e).isNone && checkThreeTree f d reqs c es s
  | .fork left right,e::es,s =>
      match grow 18 d s e with
      | none => false
      | some t => checkThreeTree f d reqs left es s && checkThreeTree f d reqs right es t
  | _,[],_ => false

theorem three_grow_placed_eq (d : Data) (pre : List Edge) (e : Edge) (t : Prefix)
    (h : grow 18 d (placed 18 d pre) e=some t) :
    t=placed 18 d (pre++[e]) := by
  unfold grow at h
  split at h
  · have hp : placed 18 d (pre++[e])=
        ⟨pre++[e],addEdge (placed 18 d pre).g (18+e.1) (18+e.2)⟩ := by
      simp [placed,addEdges,List.map_append,List.foldl_append]
    rw [hp]
    exact (Option.some.inj h).symm
  · contradiction


theorem rejectThreeTree_sound (f : C9NineThree.Frame) (d : Data) (reqs : List ThreeReq)
    (full : List Edge)
    (hcap : ∀ pp,pp.Sublist full→∀ e∈mandatory f,
      edgeCollision (placed 18 d pp).g e=false)
    (hmet : ∀ r∈reqs,threeReqMet f full r=true)
    (hfinal : C9NineThree.finalOK f d
      (asPPData (C9NineThree.P f) 18 d (placed 18 d full))=true)
    (c : ThreeRejectTree) :
    ∀ {es pre selected : List Edge} {z : Prefix},
      selected.Sublist es→pre++selected=full→
      CleanTrace (grow 18 d) flagged (placed 18 d pre) selected z→
      checkThreeTree f d reqs c es (placed 18 d pre)=true→False := by
  induction c with
  | collision root =>
    intro es pre selected z hs he ht hc
    have hh : (mandatory f).contains root=true ∧ edgeCollision (placed 18 d pre).g root=true := by
      simpa only [checkThreeTree,Bool.and_eq_true] using hc
    have hm := List.contains_iff_mem.mp hh.1
    have hp : pre.Sublist full := by
      rw [←he]
      exact List.sublist_append_left _ _
    have hbad := hh.2
    rw [hcap pre hp root hm] at hbad
    contradiction
  | demand r =>
    intro es pre selected z hs he ht hc
    have hh : reqs.contains r=true ∧ ((!threeReqMet f (pre++es) r)=true) := by
      simpa only [checkThreeTree,placed,Bool.and_eq_true] using hc
    have hr := hmet r (List.contains_iff_mem.mp hh.1)
    obtain ⟨e,hm,hw⟩ := List.any_eq_true.mp hr
    have hsub : full.Sublist (pre++es) := by rw [←he]; exact hs.append_left pre
    have hp : e∈pre++es := hsub.subset hm
    have ht' : threeReqMet f (pre++es) r=true :=
      List.any_eq_true.mpr ⟨e,hp,hw⟩
    have hn := hh.2
    change ((!threeReqMet f (pre++es) r)=true) at hn
    simp [ht'] at hn
  | leaf r =>
    intro es pre selected z hs he ht hc
    have hh : es.isEmpty=true ∧
        reasonBad f d (asPPData (C9NineThree.P f) 18 d (placed 18 d pre)) r=true := by
      simpa only [checkThreeTree,Bool.and_eq_true] using hc
    have hnil : es=[] := by cases es <;> simp_all
    subst es
    cases hs
    cases ht
    have hpre : pre=full := by simpa using he
    subst pre
    have hn := hh.2
    rw [reasonBad_false f d _ hfinal r] at hn
    contradiction
  | skip c ih =>
    intro es pre selected z hs he ht hc
    cases es with
    | nil => simp [checkThreeTree] at hc
    | cons e es =>
      cases hg : grow 18 d (placed 18 d pre) e with
      | none =>
        have htail : checkThreeTree f d reqs c es (placed 18 d pre)=true := by simpa [checkThreeTree,hg] using hc
        cases hs with
        | @cons s t a hsub => exact ih hsub he ht htail
        | @cons_cons s t a hsub =>
          cases ht with
          | cons hk _ _ => rw [hg] at hk; contradiction
      | some t => simp [checkThreeTree,hg] at hc
  | fork l r ihl ihr =>
    intro es pre selected z hs he ht hc
    cases es with
    | nil => simp [checkThreeTree] at hc
    | cons e es =>
      cases hg : grow 18 d (placed 18 d pre) e with
      | none => simp [checkThreeTree,hg] at hc
      | some t =>
        have hh : checkThreeTree f d reqs l es (placed 18 d pre)=true ∧ checkThreeTree f d reqs r es t=true := by
          simpa [checkThreeTree,hg] using hc
        cases hs with
        | @cons s t a hsub => exact ihl hsub he ht hh.1
        | @cons_cons s t a hsub =>
          cases ht with
          | cons hk hclear hrest =>
            rw [hg] at hk
            have hstep := three_grow_placed_eq d pre e t hg
            cases Option.some.inj hk
            rw [hstep] at hrest
            exact ihr hsub (by simpa [List.append_assoc] using he) hrest (by simpa [hstep] using hh.2)



#print axioms reasonBad_false
#print axioms three_grow_placed_eq
#print axioms rejectThreeTree_sound
end C9Collision
