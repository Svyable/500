/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Necessary-demand pruning for a three-direct core. The output may overcover
actual frames; completeness, not equality to the old enumerator, is required.
-/
module
public import C9NineThreeModel
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
def missingDemands (es : List Edge) : List Edge :=
  let g := directGraph es
  ((List.range 9).flatMap fun i=>(List.range 9).map fun j=>(i,j)).filter
    (fun e=> !(near g e.1 e.2 3 ||
      near g ((e.1+1)%9) e.2 3 ||
      near g e.1 (9+e.2) 3 ||
      near g ((e.1+1)%9) (9+e.2) 3))

def maskMeets (e : Edge) (s : List Nat) : Bool :=
  s.contains e.2 && (s.contains e.1 || s.contains ((e.1+1)%9))

def coversDemands (req : List Edge) (ms : List (List Nat)) : Bool :=
  req.all (fun e=>ms.any (maskMeets e))

def parentDegreeOK (es : List Edge) (ms : List (List Nat)) : Bool :=
  (List.range 9).all fun u=>decide ((neighbours es u).length+sharedDegree ms u≤2)

theorem coversDemands_mono (req : List Edge) {a b : List (List Nat)}
    (h : a.Sublist b) (ha : coversDemands req a=true) : coversDemands req b=true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨s,hs,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha e he)
  exact List.any_eq_true.mpr ⟨s,h.subset hs,hc⟩

theorem parentDegreeOK_down (es : List Edge) {a b : List (List Nat)}
    (h : a.Sublist b) (hb : parentDegreeOK es b=true) : parentDegreeOK es a=true := by
  apply List.all_eq_true.mpr
  intro u hu
  have hd := of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have hl := (h.filter (fun s=>s.contains u)).length_le
  change sharedDegree a u≤sharedDegree b u at hl
  apply decide_eq_true
  omega

def chooseSharedPruned (es req : List Edge) (prefix : List (List Nat))
    (xs : List (List Nat)) (B : Nat) : List (List (List Nat)) :=
  if parentDegreeOK es prefix && coversDemands req (prefix++xs) then
    match xs with
    | [] => [[]]
    | x::rs =>
      if (x.length-1)*x.length≤B then
        (chooseSharedPruned es req (prefix++[x]) rs (B-(x.length-1)*x.length)).map (fun ys=>x::ys) ++
          chooseSharedPruned es req prefix rs B
      else chooseSharedPruned es req prefix rs B
  else []

theorem pruneGuard (es req : List Edge) {ms xs : List (List Nat)}
    (h : ms.Sublist xs) (prefix : List (List Nat))
    (hd : parentDegreeOK es (prefix++ms)=true)
    (hc : coversDemands req (prefix++ms)=true) :
    (parentDegreeOK es prefix && coversDemands req (prefix++xs))=true := by
  have hp : parentDegreeOK es prefix=true :=
    parentDegreeOK_down es (by simpa using (List.Sublist.slnil : [].Sublist ms).append_left prefix) hd
  have hcover := coversDemands_mono req (h.append_left prefix) hc
  rw [hp,hcover]
  rfl

theorem chooseSharedPruned_complete (es req : List Edge) {ms xs : List (List Nat)}
    (h : ms.Sublist xs) (prefix : List (List Nat)) (B : Nat)
    (hb : loss ms≤B) (hd : parentDegreeOK es (prefix++ms)=true)
    (hc : coversDemands req (prefix++ms)=true) :
    ms∈chooseSharedPruned es req prefix xs B := by
  induction h generalizing prefix B with
  | slnil =>
    have hg := pruneGuard es req List.Sublist.slnil prefix hd hc
    simp [chooseSharedPruned,hg]
  | @cons s xs e h ih =>
    have hg := pruneGuard es req (List.Sublist.cons e h) prefix hd hc
    by_cases he : (e.length-1)*e.length≤B
    · simp only [chooseSharedPruned,hg,ite_true,he,List.mem_append]
      exact Or.inr (ih prefix B hb hd hc)
    · simp only [chooseSharedPruned,hg,ite_true,he,ite_false]
      exact ih prefix B hb hd hc
  | @cons_cons s xs e h ih =>
    have hg := pruneGuard es req (List.Sublist.cons_cons e h) prefix hd hc
    have he : (e.length-1)*e.length≤B := by simp [loss] at hb; omega
    have ht : loss s≤B-(e.length-1)*e.length := by simp [loss] at hb ⊢; omega
    have hd' : parentDegreeOK es ((prefix++[e])++s)=true := by simpa [List.append_assoc] using hd
    have hc' : coversDemands req ((prefix++[e])++s)=true := by simpa [List.append_assoc] using hc
    simp only [chooseSharedPruned,hg,ite_true,he,List.mem_append]
    exact Or.inl (List.mem_map_of_mem (ih _ _ ht hd' hc'))

def generatedSharedPruned (es : List Edge) : List Frame :=
  (chooseSharedPruned es (missingDemands es) [] (sharedAllowed es) 8).map fun ms=>⟨es,ms⟩

theorem generatedPruned_complete (f : Frame)
    (hs : f.shared.Sublist (sharedAllowed f.direct))
    (hl : loss f.shared≤8)
    (hd : parentDegreeOK f.direct f.shared=true)
    (hc : coversDemands (missingDemands f.direct) f.shared=true) :
    f∈generatedSharedPruned f.direct := by
  cases f with
  | mk direct shared =>
    apply List.mem_map.mpr
    exact ⟨shared,chooseSharedPruned_complete direct (missingDemands direct) hs [] 8 hl hd hc,rfl⟩

/-- The first actual canonical direct core, without importing the 417-frame table. -/
def pruneCore0 : List Edge := [(0,3),(0,5),(1,4)]

theorem pruneCore0_missing : (missingDemands pruneCore0).length=4 := by decide +kernel

theorem pruneCore0_empty_rejected : coversDemands (missingDemands pruneCore0) []=false := by decide +kernel

theorem pruneCore0_count : (generatedSharedPruned pruneCore0).length=50 := by decide +kernel

#print axioms coversDemands_mono
#print axioms parentDegreeOK_down
#print axioms pruneGuard
#print axioms chooseSharedPruned_complete
#print axioms generatedPruned_complete
#print axioms pruneCore0_missing
#print axioms pruneCore0_empty_rejected
#print axioms pruneCore0_count
end C9NineThree
