/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelvePartial
import TwelveBlocks
open Finset
namespace Erdos539Twelve
set_option maxRecDepth 10000

lemma walkAux_done_subperm (d : ℕ) (bs : List ℕ) (target : ℕ)
    (old rem done : List ℕ) (K : Finset ℕ)
    {r : List ℕ} (hr : r∈walkAux d bs target old rem done K) :
    done.Subperm r := by
  induction old generalizing rem done K with
  | nil =>
    simp only [walkAux] at hr
    split_ifs at hr with he
    · simp only [List.mem_singleton] at hr
      subst r
      exact (List.reverse_perm done).symm.subperm
    · simp at hr
  | cons a as ih =>
    simp only [walkAux,List.mem_flatMap] at hr
    obtain ⟨v,hv,hr⟩ := hr
    split_ifs at hr
    · exact (List.sublist_cons_self _ _).subperm.trans (ih _ _ _ hr)
    · simp at hr
    · simp at hr

/-- Once the chosen duplicate group is exhausted, no later row
can rescue a missing split. -/
lemma walkAux_split_needed (d : ℕ) (bs : List ℕ) (target : ℕ)
    (old rem done : List ℕ) (K : Finset ℕ)
    (hrem : ∀ v∈rem,v<9) (hnot : target∉old)
    {r : List ℕ} (hr : r∈walkAux d bs target old rem done K) :
    1<((done.filter fun x=>x/9=target).toFinset.card) := by
  induction old generalizing rem done K with
  | nil =>
    simp only [walkAux] at hr
    split_ifs at hr with he
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      exact he.1.2
    · simp at hr
  | cons a as ih =>
    simp only [walkAux,List.mem_flatMap] at hr
    obtain ⟨v,hv,hr⟩ := hr
    have hv' := hrem v (List.mem_eraseDups.mp hv)
    have han : a≠target := by
      intro he
      exact hnot (by simp [he])
    have has : target∉as := fun h=>hnot (by simp [h])
    have hne : (9*a+v)/9≠target := by
      have h : (9*a+v)/9=a := by omega
      rwa [h]
    split_ifs at hr
    · have hh := ih _ _ _ (fun z hz=>hrem z (List.mem_of_mem_erase hz)) has hr
      simp [hne] at hh
      simpa [List.toFinset_filter] using hh
    · simp at hr
    · simp at hr

theorem splitOK_sound (d : ℕ) (bs : List ℕ) (target : ℕ)
    (old rem done : List ℕ) (K : Finset ℕ)
    (hrem : ∀ v∈rem,v<9)
    {r : List ℕ} (hr : r∈walkAux d bs target old rem done K) :
    splitOK target old done=true := by
  by_cases ht : target∈old
  · simp [splitOK,ht]
  · have h := walkAux_split_needed d bs target old rem done K hrem ht hr
    simpa [splitOK,ht,List.toFinset_filter] using h

lemma checkAuxP_sound (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State)
    (old rem done K : List ℕ) (hK : K.Nodup)
    (h : checkAuxP d bs target kids old rem done K=true)
    (hrem : ∀ v∈rem,v<9)
    {r : List ℕ} (hr : r∈walkAux d bs target old rem done K.toFinset)
    (hm : ∀ P : List ℕ, P.Subperm r → multiplicityOK d P=true) : (r,bs)∈kids := by
  induction old generalizing rem done K with
  | nil =>
    have heq := budgetList_eq K hK bs 0
    by_cases he : (rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
      budgetOK K.toFinset bs 0)=true
    · simp only [walkAux,he,ite_true,List.mem_singleton] at hr
      subst r
      have hm' := hm _ (List.Subperm.refl _)
      simp only [checkAuxP,heq,he,ite_true,hm',Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
      exact h
    · change r∈(if (rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) && budgetOK K.toFinset bs 0)=true then [done.reverse] else []) at hr
      rw [ite_eq_right he] at hr
      simp at hr
  | cons a as ih =>
    simp only [walkAux,List.mem_flatMap] at hr
    obtain ⟨v,hv,hr⟩ := hr
    have hh := List.all_eq_true.mp h v hv
    let x := 9*a+v
    let K' := plusList d x done K
    have hK' : K'.Nodup := plusList_nodup _ _ _ _ hK
    have hset : K'.toFinset=plusKeys d x done K.toFinset := plusList_set _ _ _ _
    have hcard := List.toFinset_card_of_nodup hK'
    have hbudget := budgetList_eq K' hK' bs 0
    have hfibre := fibreList_eq K' (x::done) hK'
    by_cases hx : done.headD 0≤x
    · have hx' : decide (done.headD 0≤x)=true := decide_eq_true hx
      change r∈(if decide (done.headD 0≤x) then
        if (plusKeys d x done K.toFinset).card≤9 ∧ budgetOK (plusKeys d x done K.toFinset) bs 0=true ∧ fibreOK (plusKeys d x done K.toFinset) (x::done)=true then
          walkAux d bs target as (rem.erase v) (x::done) (plusKeys d x done K.toFinset) else [] else []) at hr
      rw [←hset] at hr
      simp only [hx',ite_true, hcard, ←hbudget, ←hfibre] at hr
      by_cases hk : K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true
      · rw [ite_eq_left hk] at hr
        have hpart := hm _ (walkAux_done_subperm _ _ _ _ _ _ _ hr)
        have hrem' : ∀ v'∈rem.erase v,v'<9 := fun x hx=>hrem x (List.mem_of_mem_erase hx)
        have hsplit := splitOK_sound _ _ _ _ _ _ _ hrem' hr
        have hgood : checkAuxP d bs target kids as (rem.erase v) (x::done) K'=true := by
          change (if decide (done.headD 0≤x)=true then
              if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧ (K'.length<8 ∨ multiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true then
                checkAuxP d bs target kids as (rem.erase v) (x::done) K' else true else true)=true at hh
          rw [ite_eq_left hx',ite_eq_left ⟨hk.1,hk.2.1,hk.2.2,Or.inr hpart,hsplit⟩] at hh
          exact hh
        exact ih (rem.erase v) (x::done) K' hK' hgood hrem' hr
      · simp [hk] at hr
    · have hx' : ¬decide (done.headD 0≤x)=true := by simpa using hx
      change r∈(if decide (done.headD 0≤x)=true then
        if (plusKeys d x done K.toFinset).card≤9 ∧ budgetOK (plusKeys d x done K.toFinset) bs 0=true ∧ fibreOK (plusKeys d x done K.toFinset) (x::done)=true then
          walkAux d bs target as (rem.erase v) (x::done) (plusKeys d x done K.toFinset) else [] else []) at hr
      rw [ite_eq_right hx'] at hr
      simp at hr

#print axioms checkAuxP_sound
end Erdos539Twelve
