/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Compress the near-full shadow allocation check. The arithmetic spine is
independent of the dimension and of the downstream search.
-/
import TwelveKernel
open Finset
namespace Erdos539Twelve

theorem one_slack_budget (K : Finset ℕ) (w : ℕ→ℕ)
    (h0 : 0∈K) (hn : 8≤K.card) (hp : ∀ k∈K, 0<w k)
    (hs : ∑ k∈K,w k≤9) (hw : 2≤w 0) :
    K.card=8 ∧ w 0=2 ∧ ∀ k∈K,k≠0→w k=1 := by
  have hsum := sum_erase_add K w h0
  have hrest := sum_le_sum (s:=K.erase 0) (f:=fun _=>1) (g:=w)
    (by intro k hk; exact hp k (mem_of_mem_erase hk))
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem h0] at hrest
  refine ⟨by omega,by omega,?_⟩
  intro k hk hk0
  have hk' : k∈K.erase 0 := mem_erase.mpr ⟨hk0,hk⟩
  have hsum' := sum_erase_add (K.erase 0) w hk'
  have hrest' := sum_le_sum (s:=(K.erase 0).erase k) (f:=fun _=>1) (g:=w)
    (by intro i hi; exact hp i (mem_of_mem_erase (mem_of_mem_erase hi)))
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hk',card_erase_of_mem h0] at hrest'
  have hpos := hp k hk
  omega

/-- Allocation enumerator does not manufacture extra or unpaid mass. -/
lemma allocations_sound (ks : List ℕ) (b : ℕ) (A : List (ℕ×ℕ))
    (h : A∈allocations ks b) :
    A.map Prod.fst=ks ∧ (∀ p∈A,0<p.2) ∧ (A.map Prod.snd).sum≤b := by
  induction ks generalizing A b with
  | nil =>
    simp [allocations] at h
    subst A
    simp
  | cons k ks ih =>
    simp only [allocations,List.mem_flatMap] at h
    obtain ⟨n,hn,h⟩ := h
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp h
    have hNb := List.mem_range.mp hn
    obtain ⟨he,hp,hs⟩ := ih _ _ hT
    refine ⟨by simp [he],?_,?_⟩
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl|hp'
      · simp
      · exact hp p hp'
    · simp only [List.map_cons,List.sum_cons]
      omega

lemma lookup_mem_eq {A : List (ℕ×ℕ)} (h : (A.map Prod.fst).Nodup)
    {k v : ℕ} (hm : (k,v)∈A) : A.lookup k=some v := by
  induction A with
  | nil => simp at hm
  | cons p ps ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · simp
    · have hn := List.nodup_cons.mp (by simpa only [List.map_cons] using h)
      have hne : p.1≠k := by
        intro he
        apply hn.1
        exact List.mem_map.mpr ⟨(k,v),hm,he.symm⟩
      have hk : (k == p.1)=false := by simp [hne.symm]
      simpa [List.lookup,hk] using ih hn.2 hm

lemma allocation_sum_cost (A : List (ℕ×ℕ)) (h : (A.map Prod.fst).Nodup) :
    ((A.map Prod.fst).map (cost A)).sum=(A.map Prod.snd).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨k,v⟩
  simp [cost,lookup_mem_eq h hp]

lemma allocation_cost_pos (A : List (ℕ×ℕ)) (h : (A.map Prod.fst).Nodup)
    (hp : ∀ p∈A,0<p.2) {k : ℕ} (hk : k∈A.map Prod.fst) : 0<cost A k := by
  obtain ⟨⟨x,v⟩,hv,rfl⟩ := List.mem_map.mp hk
  simpa [cost,lookup_mem_eq h hv] using hp _ hv

lemma keyList_pair (d : ℕ) (R : List ℕ) {a b : ℕ} (ha:a∈R) (hb:b∈R) :
    dkey d a b∈keyList d R := by
  unfold keyList
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

lemma slack_dkey_self (d x : ℕ) : dkey d x x=0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [dkey,ih]

lemma lowerCount_two {n : ℕ} (h : 2≤n) : 2≤lowerCount n := by
  unfold lowerCount
  split_ifs <;> omega

def unitSlackWeight (k : ℕ) : ℕ := if k=0 then 2 else 1

/-- Only the zero bucket may carry an extra unit when there is a duplicate.
This replaces the enumeration of all eight/nine-bucket allocations. -/
def fastMultiplicityOK (d : ℕ) (R : List ℕ) : Bool :=
  let keys := keyList d R
  let pts := R.eraseDups
  if 8≤keys.length then
    if pts.all (fun a=>decide (R.count a≤1)) then true
    else decide (keys.length=8) &&
      pts.all (fun a=>decide (lowerCount (R.count a)≤2)) &&
      pts.all (fun a=>pts.all (fun b=>if a=b then true else
        decide (R.count a+R.count b-1≤unitSlackWeight (dkey d a b)*unitSlackWeight (dkey d b a))))
  else multiplicityOK d R

lemma slack_eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,slack_eraseDups_nodup _⟩
    simp [List.mem_eraseDups]
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem fastMultiplicityOK_sound (d : ℕ) (R : List ℕ)
    (h : multiplicityOK d R=true) : fastMultiplicityOK d R=true := by
  let keys := keyList d R
  let pts := R.eraseDups
  have hkeyN : keys.Nodup := slack_eraseDups_nodup _
  change (if 8≤keys.length then (if pts.all (fun a=>decide (R.count a≤1)) then true else _) else _)=true
  split_ifs with hk hp
  · rfl
  · unfold multiplicityOK at h
    obtain ⟨A,hA,hchecks⟩ := List.any_eq_true.mp h
    obtain ⟨he,hpos,hsum⟩ := allocations_sound keys 9 A hA
    have hN : (A.map Prod.fst).Nodup := he.symm ▸ hkeyN
    have hS := allocation_sum_cost A hN
    rw [he] at hS
    have hsumK : ∑ k∈keys.toFinset,cost A k≤9 := by
      rw [List.sum_toFinset _ hkeyN,hS]
      exact hsum
    have hposK : ∀ k∈keys.toFinset,0<cost A k := by
      intro k hk'
      apply allocation_cost_pos A hN hpos
      rw [he]
      exact List.mem_toFinset.mp hk'
    have hbad : ∃ a∈pts,2≤R.count a := by
      by_contra! hh
      apply hp
      apply List.all_eq_true.mpr
      intro a ha
      exact decide_eq_true (by have := hh a ha; omega)
    obtain ⟨a,ha,ha2⟩ := hbad
    have haR : a∈R := List.mem_eraseDups.mp ha
    have h0 : 0∈keys.toFinset := by
      apply List.mem_toFinset.mpr
      simpa [slack_dkey_self] using keyList_pair d R haR haR
    simp only [Bool.and_eq_true] at hchecks
    have hzero := of_decide_eq_true (List.all_eq_true.mp hchecks.1 a ha)
    have hw : 2≤cost A 0 := (lowerCount_two ha2).trans hzero
    have hcard : 8≤keys.toFinset.card := by
      rw [List.toFinset_card_of_nodup hkeyN]
      exact hk
    obtain ⟨hcard8,hw0,hother⟩ := one_slack_budget keys.toFinset (cost A) h0 hcard hposK hsumK hw
    have hcost (k : ℕ) (hkm:k∈keys) : cost A k=unitSlackWeight k := by
      by_cases h : k=0
      · subst k
        simp [unitSlackWeight,hw0]
      · simp [unitSlackWeight,h,hother k (List.mem_toFinset.mpr hkm) h]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · constructor
      · rw [←List.toFinset_card_of_nodup hkeyN]
        exact hcard8
      · apply List.all_eq_true.mpr
        intro x hx
        have hx' := of_decide_eq_true (List.all_eq_true.mp hchecks.1 x hx)
        rw [hw0] at hx'
        exact decide_eq_true hx'
    · apply List.all_eq_true.mpr
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hchecks.2 x hx) y hy
      by_cases heq : x=y
      · simp [heq]
      · simp only [heq,ite_false] at hh ⊢
        have hxR := List.mem_eraseDups.mp hx
        have hyR := List.mem_eraseDups.mp hy
        rwa [hcost _ (keyList_pair d R hxR hyR),hcost _ (keyList_pair d R hyR hxR)] at hh
  · exact h

/-- A faster checker with exactly the original leaf/branch semantics except
that allocation coverage is sufficient via the proven unit-slack filter. -/
def checkAuxFast (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State) :
    List ℕ→List ℕ→List ℕ→List ℕ→Bool
  | [],rem,done,K =>
      if rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
         budgetList K bs 0
      then !fastMultiplicityOK d done.reverse || decide ((done.reverse,bs)∈kids)
      else true
  | a::as,rem,done,K => rem.eraseDups.all fun v =>
      let x:=9*a+v
      if decide (done.headD 0≤x) then
        let K':=plusList d x done K
        if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧ (K'.length<8 ∨ fastMultiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true then
          checkAuxFast d bs target kids as (rem.erase v) (x::done) K'
        else true
      else true

theorem checkAuxFast_sound (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State)
    (old rem done K : List ℕ)
    (h : checkAuxFast d bs target kids old rem done K=true) :
    checkAuxP d bs target kids old rem done K=true := by
  induction old generalizing rem done K with
  | nil =>
    simp only [checkAuxFast,checkAuxP] at h ⊢
    split_ifs at h ⊢ with hc
    · by_cases hm : multiplicityOK d done.reverse=true
      · have hf := fastMultiplicityOK_sound d done.reverse hm
        simpa [hm,hf] using h
      · simp [Bool.eq_false_of_not_eq_true hm]
    · rfl
  | cons a as ih =>
    simp only [checkAuxFast,checkAuxP,List.all_eq_true] at h ⊢
    intro v hv
    have hh := h v hv
    let x := 9*a+v
    change (if decide (done.headD 0≤x) then _ else true)=true at hh ⊢
    by_cases hsort : done.headD 0≤x
    · simp only [hsort,decide_true,ite_true] at hh ⊢
      let K' := plusList d x done K
      change (if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧
        (K'.length<8 ∨ fastMultiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true then
          checkAuxFast d bs target kids as (rem.erase v) (x::done) K' else true)=true at hh
      change (if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧
        (K'.length<8 ∨ multiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true then
          checkAuxP d bs target kids as (rem.erase v) (x::done) K' else true)=true
      split_ifs with hg
      · have hf : K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧
          (K'.length<8 ∨ fastMultiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true :=
          ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1.imp id (fastMultiplicityOK_sound d _),hg.2.2.2.2⟩
        rw [ite_eq_left hf] at hh
        exact ih _ _ _ hh
      · rfl
    · have hb : decide (done.headD 0≤x)=false := Bool.eq_false_of_not_eq_true (fun h => hsort (of_decide_eq_true h))
      simp only [hb,Bool.false_eq_true,ite_false]

def checkBlockFast (a : Node) (ps : List (List ℕ×ℕ)) : Bool :=
  match firstDup a.state.1 with
  | none => false
  | some t => ps.all fun p =>
    checkAuxFast (a.state.2.length+1) (p.2::a.state.2) t a.kids
      a.state.1 (digits p.1) [] []

theorem checkBlockFast_sound (a : Node) (ps : List (List ℕ×ℕ))
    (h : checkBlockFast a ps=true) : checkBlockP a ps=true := by
  cases he : firstDup a.state.1 with
  | none => simp [checkBlockFast,he] at h
  | some t =>
    simp only [checkBlockFast,checkBlockP,he,List.all_eq_true] at h ⊢
    intro p hp
    exact checkAuxFast_sound _ _ _ _ _ _ _ _ (h p hp)

#print axioms one_slack_budget
#print axioms fastMultiplicityOK_sound
#print axioms checkBlockFast_sound
end Erdos539Twelve
