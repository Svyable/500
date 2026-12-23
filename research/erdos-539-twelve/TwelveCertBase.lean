/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveFast
namespace Erdos539Twelve
/-- Stream the exact same search as walkAux, checking each admissible
leaf immediately instead of retaining an exponential list. -/
def checkAux (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State) :
    List ℕ→List ℕ→List ℕ→List ℕ→Bool
  | [],rem,done,K =>
      if rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
         budgetList K bs 0
      then !multiplicityOK d done.reverse || decide ((done.reverse,bs)∈kids)
      else true
  | a::as,rem,done,K => rem.eraseDups.all fun v =>
      let x:=9*a+v
      if decide (done.headD 0≤x) then
        let K':=plusList d x done K
        if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true then
          checkAux d bs target kids as (rem.erase v) (x::done) K'
        else true
      else true

lemma checkAux_sound (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State)
    (old rem done K : List ℕ) (hK : K.Nodup)
    (h : checkAux d bs target kids old rem done K=true)
    {r : List ℕ} (hr : r∈walkAux d bs target old rem done K.toFinset)
    (hm : multiplicityOK d r=true) : (r,bs)∈kids := by
  induction old generalizing rem done K with
  | nil =>
    have heq := budgetList_eq K hK bs 0
    by_cases he : (rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
      budgetOK K.toFinset bs 0)=true
    · simp only [walkAux,he,ite_true,List.mem_singleton] at hr
      subst r
      simp only [checkAux,heq,he,ite_true,hm,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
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
        have hgood : checkAux d bs target kids as (rem.erase v) (x::done) K'=true := by
          change (if decide (done.headD 0≤x)=true then
              if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true then
                checkAux d bs target kids as (rem.erase v) (x::done) K' else true else true)=true at hh
          rw [ite_eq_left hx',ite_eq_left hk] at hh
          exact hh
        exact ih (rem.erase v) (x::done) K' hK' hgood hr
      · simp [hk] at hr
    · have hx' : ¬decide (done.headD 0≤x)=true := by simpa using hx
      change r∈(if decide (done.headD 0≤x)=true then
        if (plusKeys d x done K.toFinset).card≤9 ∧ budgetOK (plusKeys d x done K.toFinset) bs 0=true ∧ fibreOK (plusKeys d x done K.toFinset) (x::done)=true then
          walkAux d bs target as (rem.erase v) (x::done) (plusKeys d x done K.toFinset) else [] else []) at hr
      rw [ite_eq_right hx'] at hr
      simp at hr

def checkNode (a : Node) : Bool :=
  match firstDup a.state.1 with
  | none => false
  | some t => catalog.all fun p=>
      checkAux (a.state.2.length+1) (p.2::a.state.2) t a.kids
        a.state.1 (digits p.1) [] []

theorem checkNodeDup {a : Node} (h : checkNode a=true) : ∃ t,firstDup a.state.1=some t := by
  cases ht : firstDup a.state.1 with
  | none => simp [checkNode,ht] at h
  | some t => exact ⟨t,rfl⟩

theorem checkNodeChild {a : Node} (h : checkNode a=true) {z : State}
    (hz : z∈supportedChildren a.state) : z∈a.kids := by
  obtain ⟨t,ht⟩ := checkNodeDup h
  simp only [checkNode,ht] at h
  obtain ⟨hz,hm⟩ := List.mem_filter.mp hz
  simp only [children,ht,List.mem_flatMap] at hz
  obtain ⟨p,hp,hz⟩ := hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact checkAux_sound _ _ _ _ _ _ _ [] (by simp) (List.all_eq_true.mp h p hp) hr hm

end Erdos539Twelve
