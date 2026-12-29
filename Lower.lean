/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import Stars
public import Forward
public import Rate
@[expose] public section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace Erdos539Sharp
noncomputable section
open scoped Classical
local instance (priority := 10000) lowerPointEq (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _

lemma log_factor {α β : Type} {E : Finset α} {F : Finset β}
    (he:E.Nonempty) (hf:F.Nonempty) {k : ℕ} (hk : 0<k) (h:E.card≤k*F.card) :
    lnCard E ≤ Real.log k + lnCard F := by
  have hs := log_nat_le he.card_pos h
  rw [log_nat_mul _ _ hk hf.card_pos] at hs
  exact hs

lemma balance {p q d : ℕ} (hp:0<p) (hq:0<q) (hd:p+q=d)
    {s m cost c : ℝ} (hs:0≤s) (hc:0≤c) (ht:0≤cost)
    (h : (rate p+rate q)*(s-m-cost)-2*c ≤ m) :
    rate d*s-(cost+2*c) ≤ m := by
  have ha : 0<rate p := by linarith [(rate_range p).1]
  have hb : 0<rate q := by linarith [(rate_range q).1]
  have he := rate_le hp hq hd
  rw [fuse,le_div_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_right _ (show 0<1+rate p+rate q by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_right he hs,ht,mul_nonneg ha.le hc,mul_nonneg hb.le hc]

lemma pure {α β : Type} [IsEmpty α] (S : Finset (LRPair α β)) :
    (cols S).card=S.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact Prod.ext (Subsingleton.elim _ _) h

lemma pure' {α β : Type} [IsEmpty β] (S : Finset (LRPair α β)) :
    (rows S).card=S.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact Prod.ext h (Subsingleton.elim _ _)

theorem lower_uniform (D : ℕ) : ∃ c:ℝ, 0≤c ∧ ∀ (ι : Type) [Fintype ι],
    Fintype.card ι ≤ D → Forward ι (rate (Fintype.card ι)) c := by
  induction D with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro ι inst hd F hF
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨x,hx⟩ := hF
    refine ⟨x,hx,?_⟩
    have hh : F.card=1 := Finset.card_eq_one.mpr ⟨x,by
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun h => h.symm ▸ hx⟩⟩
    have hs : lnCard F=0 := by simp [lnCard,hh]
    rw [hs,mul_zero,sub_zero]
    exact lnCard_nonneg (plus_nonempty ⟨x,hx⟩ x)
  | succ D ih =>
    obtain ⟨c,hc,hind⟩ := ih
    let d := D+1
    let cost := Real.log (colours d) + Real.log (tax d) + Real.log 4
    have hcp : 0<colours d := by unfold colours; positivity
    have htp : 0<tax d := by unfold tax; positivity
    have hcl := Real.log_nonneg (show (1:ℝ)≤colours d by exact_mod_cast hcp)
    have htl := Real.log_nonneg (show (1:ℝ)≤tax d by exact_mod_cast htp)
    have h4 := Real.log_nonneg (show (1:ℝ)≤4 by norm_num)
    have ht : 0≤cost := by unfold cost; linarith
    refine ⟨cost+2*c,by positivity,?_⟩
    intro ι inst hd F hF
    by_cases hsmall : Fintype.card ι≤D
    · obtain ⟨x,hx,hh⟩ := hind ι hsmall F hF
      exact ⟨x,hx,by linarith⟩
    have he : Fintype.card ι=d := by unfold d;omega
    rw [he]
    obtain ⟨z,hz,hm⟩ := F.exists_max_image (fun x => (plusLabels F x).card) hF
    refine ⟨z,hz,?_⟩
    obtain ⟨P,E,hE,hEF,hs,hr,hl⟩ := paired_split F hF _ hm
    rw [he] at hs hr hl
    let S := splitSet P E
    have hS : S.Nonempty := splitSet_nonempty P hE
    have hsize := log_factor hF hE hcp hs
    have hcard : lnCard S=lnCard E := by simp [S,lnCard,splitSet_card]
    have hr' : lnCard (rows S) ≤ Real.log (tax d)+lp F z :=
      log_factor (rows_nonempty hS) (plus_nonempty hF z) htp hr
    have hl' : lnCard (cols S) ≤ Real.log (tax d)+lp F z :=
      log_factor (cols_nonempty hS) (plus_nonempty hF z) htp hl
    have htriv : rate d*lnCard F ≤ lnCard F := by
      simpa using mul_le_mul_of_nonneg_right (rate_range d).2 (lnCard_nonneg hF)
    let p := Fintype.card (SideP P)
    let q := Fintype.card (SideN P)
    have hd' : p+q=d := (split_dims P).trans he
    by_cases hp : p=0
    · have : IsEmpty (SideP P) := Fintype.card_eq_zero_iff.mp hp
      have heq : lnCard (cols S)=lnCard S := by unfold lnCard;rw [pure]
      unfold cost;linarith
    by_cases hq : q=0
    · have : IsEmpty (SideN P) := Fintype.card_eq_zero_iff.mp hq
      have heq : lnCard (rows S)=lnCard S := by unfold lnCard;rw [pure']
      unfold cost;linarith
    have ha : 0 ≤ rate p := by linarith [(rate_range p).1]
    have hb : 0 ≤ rate q := by linarith [(rate_range q).1]
    obtain ⟨u,hu,hprod⟩ := forward_product S hS ha hb
      (hind (SideP P) (show p≤D by unfold d at hd';omega))
      (hind (SideN P) (show q≤D by unfold d at hd';omega))
    have hub : lp (joined S) u ≤ lp F z := by
      unfold S at *
      rw [joined_splitSet] at hu ⊢
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      rw [(local_renumber (splitEquiv P) E x).1]
      exact (lp_mono hE hEF x).trans (lnCard_le_of_card_le (plus_nonempty hF x) (hm x (hEF hx)))
    apply balance (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq) hd' (lnCard_nonneg hF) hc ht
    have ha' := mul_le_mul_of_nonneg_left (show lnCard F-lp F z-cost ≤ lnCard S-lnCard (cols S)-Real.log 4 by
      unfold cost; linarith) ha
    have hb' := mul_le_mul_of_nonneg_left (show lnCard F-lp F z-cost ≤ lnCard S-lnCard (rows S)-Real.log 4 by
      unfold cost; linarith) hb
    linarith only [ha',hb',hprod,hub]

#print axioms lower_uniform
end
end Erdos539Sharp
