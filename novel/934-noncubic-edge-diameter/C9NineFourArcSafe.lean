/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourPrefixArc
@[expose] public section
namespace C9NineFour
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ppLabel (off : Nat) (e : Edge) : Edge := (off+e.1,off+e.2)

def prefixDegrees (d : Data) (P : Nat) (pre : List Edge) : Bool :=
  (List.range P).all fun u=>decide (d.q.getD u 0+(neighbours pre u).length≤3)

/-- Enumerate only cost-feasible, degree-feasible, girth-safe prefixes.
The prefix is stored in the same forward order as the selected edges. -/
def arcSafeSubsets (off P : Nat) (d : Data) (g : Graph)
    (pre : List Edge) (B : Nat) : List Edge→List (List Edge)
  | [] => if prefixArcOK d pre [] then [[]] else []
  | e::es =>
    if prefixArcOK d pre (e::es) then
      let no := arcSafeSubsets off P d g pre B es
      if edgeCost d e≤B ∧ prefixDegrees d P (pre++[e])=true ∧
        near g (ppLabel off e).1 (ppLabel off e).2 4=false then
        (arcSafeSubsets off P d (addEdge g (ppLabel off e).1 (ppLabel off e).2)
          (pre++[e]) (B-edgeCost d e) es).map (fun s=>e::s) ++ no
      else no
    else []

theorem neighbours_append (s t : List Edge) (u : Nat) :
    neighbours (s++t) u=neighbours s u ++ neighbours t u := by
  simp [neighbours,List.flatMap_append]

theorem prefixDegrees_of_extension (d : Data) (P : Nat) (pre tail : List Edge)
    (h : prefixDegrees d P (pre++tail)=true) : prefixDegrees d P pre=true := by
  simp only [prefixDegrees,List.all_eq_true,decide_eq_true_eq] at h ⊢
  intro u hu
  have hh := h u hu
  rw [neighbours_append,List.length_append] at hh
  omega

private theorem prefixGood_of_sublist (d : Data) (pre pp es : List Edge)
    (hsub : List.Sublist pp es) (hcover : (pre++pp).all (ppCover d (pre++pp))=true) :
    prefixArcOK d pre es=true := by
  apply prefixArcOK_necessary d pre es (pre++pp)
  · intro e he; exact List.mem_append.mpr (Or.inl he)
  · intro e he
    rcases List.mem_append.mp he with he|he
    · exact List.mem_append.mpr (Or.inl he)
    · exact List.mem_append.mpr (Or.inr (hsub.subset he))
  · exact hcover

theorem arcSafeSubsets_complete (off P : Nat) (d : Data) (g out : Graph)
    (pre : List Edge) (B : Nat) {pp es : List Edge}
    (hsub : List.Sublist pp es)
    (hc : ppCost d pp≤B)
    (hdegree : prefixDegrees d P (pre++pp)=true)
    (hsafe : safeEdges g (pp.map (ppLabel off))=some out)
    (hcover : (pre++pp).all (ppCover d (pre++pp))=true) :
    pp∈arcSafeSubsets off P d g pre B es := by
  induction hsub generalizing g pre B out with
  | slnil =>
    have hgood := prefixGood_of_sublist d pre [] [] (List.Sublist.slnil) hcover
    simp [arcSafeSubsets,hgood]
  | @cons s xs e h ih =>
    have hgood := prefixGood_of_sublist d pre s (e::xs) (List.Sublist.cons e h) hcover
    have hm := ih g out pre B hc hdegree hsafe hcover
    by_cases ht : edgeCost d e≤B ∧ prefixDegrees d P (pre++[e])=true ∧
      near g (ppLabel off e).1 (ppLabel off e).2 4=false
    · simp only [arcSafeSubsets,hgood,ht,ite_true,List.mem_append]
      exact Or.inr hm
    · simpa [arcSafeSubsets,hgood,ht] using hm
  | @cons_cons s xs e h ih =>
    have hgood := prefixGood_of_sublist d pre (e::s) (e::xs) (List.Sublist.cons_cons e h) hcover
    have hc' : ((pre++[e])++s).all (ppCover d ((pre++[e])++s))=true := by
      simpa [List.append_assoc] using hcover
    have he : edgeCost d e≤B := by rw [ppCost_cons] at hc; omega
    have hs : ppCost d s≤B-edgeCost d e := by rw [ppCost_cons] at hc; omega
    have hd : prefixDegrees d P ((pre++[e])++s)=true := by
      simpa [List.append_assoc] using hdegree
    have hd' := prefixDegrees_of_extension d P (pre++[e]) s hd
    have hn : near g (ppLabel off e).1 (ppLabel off e).2 4=false := by
      by_contra hh
      have ht : near g (ppLabel off e).1 (ppLabel off e).2 4=true := by
        cases hk : near g (ppLabel off e).1 (ppLabel off e).2 4 <;> simp_all
      simp [List.map_cons,safeEdges,ht] at hsafe
    have hs' : safeEdges (addEdge g (ppLabel off e).1 (ppLabel off e).2)
      (s.map (ppLabel off))=some out := by
      simpa [List.map_cons,safeEdges,hn] using hsafe
    have hm := ih _ out (pre++[e]) (B-edgeCost d e) hs hd hs' hc'
    have hcond : edgeCost d e≤B ∧ prefixDegrees d P (pre++[e])=true ∧
        near g (ppLabel off e).1 (ppLabel off e).2 4=false := ⟨he,hd',hn⟩
    simp only [arcSafeSubsets,hgood,ite_true,hcond,List.mem_append]
    exact Or.inl (List.mem_map_of_mem hm)

def ppChoicesArcSafe (f : Frame) (d : Data) : List (List Edge) :=
  arcSafeSubsets 18 (P f) d d.g [] (budget f) (ppAllowed f d)

theorem ppChoicesArcSafe_complete (f : Frame) (d : Data) (pp : List Edge) (g : Graph)
    (hsub : List.Sublist pp (ppAllowed f d)) (hc : ppCost d pp≤budget f)
    (hdegree : prefixDegrees d (P f) pp=true)
    (hsafe : safeEdges d.g (pp.map (ppLabel 18))=some g)
    (hcover : pp.all (ppCover d pp)=true) :
    pp∈ppChoicesArcSafe f d := by
  apply arcSafeSubsets_complete 18 (P f) d d.g g [] (budget f) hsub hc
  · simpa using hdegree
  · exact hsafe
  · simpa using hcover

def rejectFrameArcSafe (f : Frame) : Bool :=
  let d := data f
  if farKnown (frameUpper f d) (baseEdges f) then true
  else (ppChoicesArcSafe f d).all (rejectPP f d)

#print axioms neighbours_append
#print axioms prefixDegrees_of_extension
#print axioms arcSafeSubsets_complete
#print axioms ppChoicesArcSafe_complete
end C9NineFour
