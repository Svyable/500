import TwentyThreeFinite

namespace Erdos600.TwentyThreeFinite

private theorem all_member {A : Type} (l : List A) (f : A→Bool)
    (h : l.all f=true) {a : A} (ha : a∈l) : f a=true := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with e|e
    · subst b; exact h.1
    exact ih h.2 e

theorem xsum_append (a b : List Nat) : xsum (a++b)=xsum a+xsum b := by
  induction a with
  | nil => simp [xsum]
  | cons t ts ih => simp [xsum] at ih ⊢; omega
theorem ysum_append (a b : List Nat) : ysum (a++b)=ysum a+ysum b := by
  induction a with
  | nil => simp [ysum]
  | cons t ts ih => simp [ysum] at ih ⊢; omega

/-- The finite option table may be a relaxation, but it contains every
bounded mask satisfying the actual ordinary-column exclusions. -/
theorem matching_options (s : Scenario) (ht : matchingTables s=true)
    {m : Nat} (hm : m<4096) (ho : ordinaryOK s m=true) :
    m∈s.options[rowType m]?.getD [] := by
  simp only [matchingTables,Bool.and_eq_true] at ht
  have a := all_member _ _ ht.1 (List.mem_range.mpr hm)
  simpa [optionGood,ho] using a

/-- A false type-compatibility flag cannot hide a real allowable edge
between masks admitted by the checked option table. -/
theorem matching_typeEdge (s : Scenario) (ht : matchingTables s=true)
    {m n : Nat} (hm : m∈s.options.flatten) (hn : n∈s.options.flatten)
    (hh : Bool) (he : allowedEdge s m n hh=true) :
    typeEdge s (rowType m) (rowType n) hh=true := by
  simp only [matchingTables,Bool.and_eq_true] at ht
  have h := all_member _ _ (all_member _ _ ht.2 hm) hn
  cases hh <;> simp_all [pairGood]

/-- A valid list of masks follows its type-option roster. -/
theorem follows_actual (s : Scenario) (ht : matchingTables s=true)
    (rows : List Nat) (h : ∀ m∈rows,m<4096 ∧ ordinaryOK s m=true) :
    Follows s (rows.map rowType) rows := by
  induction rows with
  | nil => exact .nil
  | cons m rows ih =>
    have a := h m (by simp)
    exact .cons (matching_options s ht a.1 a.2)
      (ih (fun z hz=>h z (by simp [hz])))

/-- An ordinary low roster is included in the type enumeration. -/
theorem lowCandidates_noTen_complete (s : Scenario) (l : List Nat)
    (hn : ¬(s.R=7 ∧ s.special=6))
    (hl : l.length=10-s.R) (hs : l.Pairwise (fun a b:Nat=>a≤b))
    (hopt : ∀ t∈l,t∈s.lowTypes) :
    l∈lowCandidates s (xsum l) (ysum l) := by
  unfold lowCandidates
  rw [if_neg hn]
  have h := chooseTypes_complete s.lowTypes l 0 (xsum l) (ysum l) hopt hs
    (fun t _=>Nat.zero_le t) (by omega) (by omega)
  rw [hl] at h
  simp [h]

/-- The special outside degree-ten row is a distinguished last row, not
interchangeable with the degree-eleven type roster. -/
theorem lowCandidates_ten_complete (s : Scenario) (l : List Nat) (t : Nat)
    (hn : s.R=7 ∧ s.special=6)
    (hl : l.length=9-s.R) (hs : l.Pairwise (fun a b:Nat=>a≤b))
    (hopt : ∀ z∈l,z∈s.lowTypes) (ht : t∈s.lowTenTypes) :
    l++[t]∈lowCandidates s (xsum (l++[t])) (ysum (l++[t])) := by
  unfold lowCandidates
  rw [if_pos hn]
  apply List.mem_flatMap.mpr
  refine ⟨t,ht,?_⟩
  rw [xsum_append,ysum_append]
  have ex : xsum [t]=t/10 := by simp [xsum]
  have ey : ysum [t]=t%10 := by simp [ysum]
  rw [ex,ey,if_pos (show t/10≤xsum l+t/10 ∧ t%10≤ysum l+t%10 by omega)]
  have h := chooseTypes_complete s.lowTypes l 0 (xsum l) (ysum l) hopt hs
    (fun z _=>Nat.zero_le z) (by omega) (by omega)
  rw [hl] at h
  have ex' : xsum (l++[t])=xsum l+t/10 := by rw [xsum_append,ex]
  have ey' : ysum (l++[t])=ysum l+t%10 := by rw [ysum_append,ey]
  simp [ex',ey',h]

/-- Every high/low type roster with exact totals and the necessary type
capacity filter is included in the finite profile enumeration. -/
theorem profiles_complete (s : Scenario) (h l : List Nat)
    (hh : h.length=s.R) (hs : h.Pairwise (fun a b:Nat=>a≤b))
    (hopt : ∀ t∈h,t∈s.highTypes)
    (hx : xsum (h++l)=18) (hy : ysum (h++l)=yTotal s)
    (hmin : 6*(s.R-5)≤xsum h)
    (hlow : l∈lowCandidates s (xsum l) (ysum l))
    (hcap : profileOK s (h++l)=true) : h++l∈profiles s := by
  rw [xsum_append] at hx
  rw [ysum_append] at hy
  have hp := chooseTypes_complete s.highTypes h 0 18 (yTotal s) hopt hs
    (fun t _=>Nat.zero_le t) (by omega) (by omega)
  rw [hh] at hp
  unfold profiles
  apply List.mem_filter.mpr
  refine ⟨?_,hcap⟩
  apply List.mem_flatMap.mpr
  refine ⟨h,hp,?_⟩
  rw [if_pos hmin]
  have ex : 18-xsum h=xsum l := by omega
  have ey : yTotal s-ysum h=ysum l := by omega
  rw [ex,ey]
  exact List.mem_map.mpr ⟨l,hlow,rfl⟩

/-- Composition gate: a checked profile list and a checked recursive
closure exclude every assignment that supplies the actual prefix and
terminal constraints. No claim is made until graph transport pays those premises. -/
theorem no_checked_model (s : Scenario) (candidates : List (List Nat)) (types rows : List Nat)
    (hcover : (profiles s).all (fun p=>candidates.contains p)=true)
    (hclosed : candidates.all (fun p=>!(explore s p p []))=true)
    (hprofile : types∈profiles s) (hf : Follows s types rows)
    (hp : ∀ a b : List Nat,rows=a++b → partialOK s types a=true)
    (hl : fullOK s types rows=true) : False := by
  have hm : types∈candidates := by
    simpa using all_member _ _ hcover hprofile
  have hc := all_member _ _ hclosed hm
  have he := explore_complete s types types rows [] hf
    (fun a b eq=>by simpa using hp a b eq) (by simpa using hl)
  simp [he] at hc

#print axioms matching_options
#print axioms matching_typeEdge
#print axioms follows_actual
#print axioms lowCandidates_noTen_complete
#print axioms lowCandidates_ten_complete
#print axioms profiles_complete
#print axioms no_checked_model

end Erdos600.TwentyThreeFinite
