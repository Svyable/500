/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Demand-aware witnessed checker for actual nine-spoke/four-direct completions.
Leaves carry a mandatory root, a demand pair, or a failing positive coordinate.
The source checker is pure Lean; external enumeration is not trusted.
-/
module
public import C9CollisionSearch
public import C9NineFourDemandCharge
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Req := Edge×Edge
def reqValid (f : C9NineFour.Frame) (r : Req) : Bool :=
  C9NineFour.demandValid f (r,0)

def reqMet (f : C9NineFour.Frame) (pp : List Edge) (r : Req) : Bool :=
  pp.any (C9NineFour.crossesDemand f r.1 r.2)

def localAt (f : C9NineFour.Frame) (d : Data) (p : PPData) (u : Nat) : Bool :=
  let rows := (List.range 4).flatMap (C9NineFour.crossDomain f d p)
  let r := p.rem.getD u 0
  let eligible := rows.filter (fun s=>s.contains u)
  if r=0 then true else if r=1 then !eligible.isEmpty else
    if r=2 then eligible.any (fun a=>eligible.any (fun b=>
      (removeLabel a u).all (fun v=>!(removeLabel b u).contains v)))
    else false

theorem localAt_true_of_OK (f : C9NineFour.Frame) (d : Data) (p : PPData) (u : Nat)
    (hu : u<C9NineFour.P f) (h : C9NineFour.localCrossOK f d p=true) :
    localAt f d p u=true := by
  change (List.range (C9NineFour.P f)).all (localAt f d p)=true at h
  exact List.all_eq_true.mp h u (List.mem_range.mpr hu)

inductive RejectTree where
  | collision (root : Edge)
  | demand (r : Req)
  | localFail (u : Nat)
  | skip (c : RejectTree)
  | fork (left right : RejectTree)

def checkTree (f : C9NineFour.Frame) (d : Data) (reqs : List Req) :
    RejectTree → List Edge → Prefix → Bool
  | .collision root,_,s => (C9NineFour.baseEdges f).contains root && edgeCollision s.g root
  | .demand r,es,s => reqs.contains r && !reqMet f (s.pp++es) r
  | .localFail u,es,s => es.isEmpty && decide (u<C9NineFour.P f) &&
      !localAt f d (asPPData (C9NineFour.P f) 18 d s) u
  | .skip c, e::es,s =>
      (grow 18 d s e).isNone && checkTree f d reqs c es s
  | .fork left right,e::es,s =>
      match grow 18 d s e with
      | none => false
      | some t => checkTree f d reqs left es s && checkTree f d reqs right es t
  | _,[],_ => false

theorem grow_placed_eq (d : Data) (pre : List Edge) (e : Edge) (t : Prefix)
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

/-- Actual complete selection must pass every supplied mandatory demand,
every mandatory-root collision constraint, and its final local cross-row test.
The witness tree proves no such clean trace survives. Skipped candidates are
pruned only when the exact grow operation refuses them. -/
theorem rejectTree_sound (f : C9NineFour.Frame) (d : Data) (reqs : List Req)
    (full : List Edge)
    (hcap : ∀ pp,pp.Sublist full→∀ e∈C9NineFour.baseEdges f,
      edgeCollision (placed 18 d pp).g e=false)
    (hmet : ∀ r∈reqs,reqMet f full r=true)
    (hfinal : C9NineFour.localCrossOK f d
      (asPPData (C9NineFour.P f) 18 d (placed 18 d full))=true)
    (c : RejectTree) :
    ∀ {es pre selected : List Edge} {z : Prefix},
      selected.Sublist es→pre++selected=full→
      CleanTrace (grow 18 d) flagged (placed 18 d pre) selected z→
      checkTree f d reqs c es (placed 18 d pre)=true→False := by
  induction c with
  | collision root =>
    intro es pre selected z hs he ht hc
    have hh : (C9NineFour.baseEdges f).contains root=true ∧ edgeCollision (placed 18 d pre).g root=true := by
      simpa only [checkTree,Bool.and_eq_true] using hc
    have hm := List.contains_iff_mem.mp hh.1
    have hp : pre.Sublist full := by
      rw [←he]
      exact List.sublist_append_left _ _
    have hbad := hh.2
    rw [hcap pre hp root hm] at hbad
    contradiction
  | demand r =>
    intro es pre selected z hs he ht hc
    have hh : reqs.contains r=true ∧ ((!reqMet f (pre++es) r)=true) := by
      simpa only [checkTree,placed,Bool.and_eq_true] using hc
    have hr := hmet r (List.contains_iff_mem.mp hh.1)
    obtain ⟨e,hm,hw⟩ := List.any_eq_true.mp hr
    have hsub : full.Sublist (pre++es) := by rw [←he]; exact hs.append_left pre
    have hp : e∈pre++es := hsub.subset hm
    have ht' : reqMet f (pre++es) r=true :=
      List.any_eq_true.mpr ⟨e,hp,hw⟩
    have hn := hh.2
    change ((!reqMet f (pre++es) r)=true) at hn
    simp [ht'] at hn
  | localFail u =>
    intro es pre selected z hs he ht hc
    have hh : (es.isEmpty=true ∧ decide (u<C9NineFour.P f)=true) ∧
        ((!localAt f d (asPPData (C9NineFour.P f) 18 d (placed 18 d pre)) u)=true) := by
      simpa only [checkTree,Bool.and_eq_true] using hc
    have hempty := hh.1.1
    have hu := of_decide_eq_true hh.1.2
    have hnil : es=[] := by cases es <;> simp_all
    subst es
    cases hs
    cases ht
    have hpre : pre=full := by simpa using he
    subst pre
    have ht' := localAt_true_of_OK f d (asPPData (C9NineFour.P f) 18 d (placed 18 d full)) u hu hfinal
    have hn := hh.2
    simp [ht'] at hn
  | skip c ih =>
    intro es pre selected z hs he ht hc
    cases es with
    | nil => simp [checkTree] at hc
    | cons e es =>
      cases hg : grow 18 d (placed 18 d pre) e with
      | none =>
        have htail : checkTree f d reqs c es (placed 18 d pre)=true := by simpa [checkTree,hg] using hc
        cases hs with
        | @cons s t a hsub => exact ih hsub he ht htail
        | @cons_cons s t a hsub =>
          cases ht with
          | cons hk _ _ => rw [hg] at hk; contradiction
      | some t => simp [checkTree,hg] at hc
  | fork l r ihl ihr =>
    intro es pre selected z hs he ht hc
    cases es with
    | nil => simp [checkTree] at hc
    | cons e es =>
      cases hg : grow 18 d (placed 18 d pre) e with
      | none => simp [checkTree,hg] at hc
      | some t =>
        have hh : checkTree f d reqs l es (placed 18 d pre)=true ∧ checkTree f d reqs r es t=true := by
          simpa [checkTree,hg] using hc
        cases hs with
        | @cons s t a hsub => exact ihl hsub he ht hh.1
        | @cons_cons s t a hsub =>
          cases ht with
          | cons hk hclear hrest =>
            rw [hg] at hk
            have hstep := grow_placed_eq d pre e t hg
            cases Option.some.inj hk
            rw [hstep] at hrest
            exact ihr hsub (by simpa [List.append_assoc] using he) hrest (by simpa [hstep] using hh.2)

end C9Collision
#print axioms C9Collision.localAt_true_of_OK
#print axioms C9Collision.grow_placed_eq
#print axioms C9Collision.rejectTree_sound
