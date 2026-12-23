/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveActual
open Finset Erdos539Small Erdos539Eight Erdos539Nine
namespace Erdos539Twelve
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
open Classical

def profileKey {ι : Type*} (F : Finset (V ι)) (i : ι) : List ℕ × ℕ :=
  ((List.range (levels F i).card).map (hist F i),(fiber (shadow F) i 0).card)

lemma maximal_profile {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) :
    ∃ i : ι, ∃ j : ℕ, ∃ hj : j<catalog.length,
      2≤(levels F i).card ∧ catalog[j]=profileKey F i ∧
      ∀ k : ι, 2≤(levels F k).card → profileKey F k∈catalog.take (j+1) := by
  let J := (Finset.range catalog.length).filter (fun j =>
    ∃ i : ι, 2≤(levels F i).card ∧ catalog[j]?=some (profileKey F i))
  have hJ : J.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<F.card by omega)
    have he : ∃ i,x i≠y i := by by_contra! h; exact hxy (funext h)
    obtain ⟨i,hi⟩ := he
    have hlevels : 2≤(levels F i).card :=
      one_lt_card.mpr ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hi⟩
    have hp := coordinate_catalog F i hF hD hlevels
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      by_contra! h
      rw [List.getElem?_eq_none h] at hj
      contradiction), i,hlevels,hj⟩⟩
  let j := J.max' hJ
  have hjmem := Finset.max'_mem J hJ
  obtain ⟨hj0,i,hi,he⟩ := Finset.mem_filter.mp hjmem
  have hj : j<catalog.length := Finset.mem_range.mp hj0
  have he' : catalog[j]=profileKey F i := by
    change catalog[j]?=some (profileKey F i) at he
    rw [List.getElem?_eq_getElem hj] at he
    exact Option.some.inj he
  refine ⟨i,j,hj,hi,he',?_⟩
  intro k hk
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp (coordinate_catalog F k hF hD hk)
  have hq' : q<catalog.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hq
    contradiction
  have hqmem : q∈J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq',k,hk,hq⟩
  have hle : q≤j := Finset.le_max' _ _ hqmem
  apply List.mem_iff_getElem?.mpr
  refine ⟨q,?_⟩
  rw [List.getElem?_take]
  simp [show q<j+1 by omega,hq,profileKey]

def childrenFrom (ps : List (List ℕ×ℕ)) (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  match firstDup state.1 with
  | none => []
  | some target => ps.flatMap fun p=>
    (walk (state.2.length+1) (p.2::state.2) target (digits p.1) state.1 [] ∅).map
      (fun r=>(r,p.2::state.2))

def supportedFrom (ps : List (List ℕ×ℕ)) (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  (childrenFrom ps state).filter fun p=>multiplicityOK p.2.length p.1

lemma initial_profile_state {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (i : ι) (hi : 2≤(levels F i).card) :
    (rows F [i],bounds F [i])=(digits (profileKey F i).1,[(profileKey F i).2]) := by
  have hp := actual_digits_perm F hF hD i hi []
  have hmap : (rows F [i]).map (·%9)=rows F [i] := by
    conv_rhs => rw [← List.map_id (rows F [i])]
    apply List.map_congr_left
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (rows_mem F [i]).mp hx
    have hlt := rowRank_lt F i hF hD hi hz
    change (9*0+rankIn (levels F i) (z i))%9=9*0+rankIn (levels F i) (z i)
    omega
  rw [hmap] at hp
  have hsort : (digits (profileKey F i).1).SortedLE := by
    have hc : catalog.all (fun p=>decide (digits p.1).SortedLE)=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hc _ (coordinate_catalog F i hF hD hi))
  have he := List.Perm.eq_of_sortedLE (rows_sorted F [i]) hsort hp
  exact Prod.ext he rfl

theorem actual_child_from {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card)
    (ps : List (List ℕ×ℕ)) (hpall : ∀ i : ι,2≤(levels F i).card → profileKey F i∈ps)
    {t : ℕ} (ht : firstDup (rows F cs)=some t) :
    ∃ i, 2≤(levels F i).card ∧
      (rows F (i::cs),bounds F (i::cs))∈supportedFrom ps (rows F cs,bounds F cs) := by
  obtain ⟨x,hx,y,hy,hne,hxt,hyt⟩ := has_duplicate_points F cs ht
  have hex : ∃ i,x i≠y i := by by_contra! h; exact hne (funext h)
  obtain ⟨i,hxy⟩ := hex
  have hi : 2≤(levels F i).card :=
    one_lt_card.mpr ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hxy⟩
  have hc' : ∀ j∈i::cs,2≤(levels F j).card := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact hc j hj
  let R := rows F (i::cs)
  let bs := bounds F (i::cs)
  have hgood : (keySet (i::cs).length R).card≤9 := by
    rw [rows_keyset F hF hD (i::cs) hc']
    exact card_image_le.trans hD
  have hbudget := rows_budget F hF hD (i::cs) hc'
  have hfibre := rows_fibreOK F hF hD (i::cs) hc'
  have hsplit : 1<(R.filter fun z=>z/9=t).toFinset.card := by
    let a := rowCode F (i::cs) x
    let b := rowCode F (i::cs) y
    have ha : a∈R := (rows_mem F _).mpr ⟨x,hx,rfl⟩
    have hb : b∈R := (rows_mem F _).mpr ⟨y,hy,rfl⟩
    have hax := rowRank_lt F i hF hD hi hx
    have hby := rowRank_lt F i hF hD hi hy
    have had : a/9=t := by change (9*rowCode F cs x+rankIn (levels F i) (x i))/9=t; omega
    have hbd : b/9=t := by change (9*rowCode F cs y+rankIn (levels F i) (y i))/9=t; omega
    have hr := mt (rankIn_eq (S:=levels F i) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).mp hxy
    have hab : a≠b := by
      change 9*rowCode F cs x+rankIn (levels F i) (x i)≠9*rowCode F cs y+rankIn (levels F i) (y i)
      omega
    apply one_lt_card.mpr
    exact ⟨a,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha,by simpa using had⟩),
      b,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb,by simpa using hbd⟩),hab⟩
  refine ⟨i,hi,?_⟩
  change (R,bs)∈supportedFrom ps (rows F cs,bounds F cs)
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · simp only [childrenFrom,ht]
    apply List.mem_flatMap.mpr
    let p := (((List.range (levels F i).card).map (hist F i)),(fiber (shadow F) i 0).card)
    refine ⟨p,hpall i hi,?_⟩
    apply List.mem_map.mpr
    refine ⟨R,?_,rfl⟩
    have h := walk_complete (cs.length+1) bs t (rows F cs) R [] (digits p.1)
      (rows_project F hF hD i hi cs) (actual_digits_perm F hF hD i hi cs)
      (by simpa using rows_sorted F (i::cs)) (by simpa using hgood)
      (by simpa using hsplit) (by simpa using hbudget) (by simpa using hfibre)
    simpa [bs,bounds,p,keySet] using h
  · change multiplicityOK bs.length R=true
    simpa [bs,bounds,R] using rows_multiplicityOK F hF hD (i::cs) hc'


#print axioms maximal_profile
#print axioms initial_profile_state
#print axioms actual_child_from
end
end Erdos539Twelve
