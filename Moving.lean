/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0
Uses Jaime Nistal's local_product_growth and logarithmic notation. -/
module
public import Lower
@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
namespace Erdos539Sharp
noncomputable section
open scoped Classical
open Real
variable {ι : Type}
local instance (priority := 10000) movingPointEq (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _

def fee (d N : ℕ) : ℝ := d*log 2 + 8*R N*log (2*(d:ℝ))

lemma half_log : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

lemma fee_low {d : ℕ} (hd:0<d) (N:ℕ) :
    (d:ℝ)*log 2 + 4*R N ≤ fee d N := by
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := half_log.trans (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ 2*d by linarith))
  unfold fee
  nlinarith only [mul_le_mul_of_nonneg_left hh (R_nonneg N)]

lemma fee_sum {p q d : ℕ} (hp:0<p) (hq:0<q) (hd:p+q=d) (N:ℕ) :
    fee p N + fee q N + (d:ℝ)*log 2 + 8*R N ≤ 2*fee d N := by
  have he : (p:ℝ)+q=d := by exact_mod_cast hd
  have hd' : 0<d := by omega
  have h : (2*(p:ℝ))*(2*q) ≤ (d:ℝ)*d := by rw [←he]; nlinarith [sq_nonneg ((p:ℝ)-q)]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity : (d:ℝ)≠0) (by positivity)] at hl
  have hs : log (2*(p:ℝ))+log (2*(q:ℝ))+1 ≤ 2*log (2*(d:ℝ)) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (d:ℝ)≠0)]
    linarith only [hl,half_log]
  unfold fee
  linarith only [congrArg (fun u:ℝ => u*log 2) he,mul_le_mul_of_nonneg_left hs (R_nonneg N)]

lemma fee_balance {p q d N : ℕ} (hp:0<p) (hq:0<q) (hd:p+q=d)
    {s m : ℝ} (hs:0≤s)
    (h : (rate p+rate q)*(s-m-d*log 2-3*R N)-fee p N-fee q N-log 2/2 ≤ m) :
    rate d*s-fee d N ≤ m := by
  have h₁ : 1 ≤ rate p+rate q := by linarith [(rate_range p).1,(rate_range q).1]
  have h₂ : rate p+rate q ≤ 2 := by linarith [(rate_range p).2,(rate_range q).2]
  have he := rate_le hp hq hd
  have ht : 0<1+rate p+rate q := by linarith
  rw [fuse,le_div_iff₀ ht] at he
  have hl : 0 ≤ fee d N-d*log 2 := by
    linarith [fee_low (show 0<d by omega) N,R_nonneg N]
  apply le_of_mul_le_mul_right _ ht
  linarith only [h,mul_le_mul_of_nonneg_right he hs,fee_sum hp hq hd N,
    mul_le_mul_of_nonneg_right h₁ hl,mul_le_mul_of_nonneg_right h₂ (R_nonneg N),
    R_ge_log2 N,R_nonneg N]

lemma common_band (F:Finset (ι→ℝ)) (hF:F.Nonempty) {N:ℕ} (hn:F.card≤N) :
    ∃ E:Finset (ι→ℝ), E.Nonempty ∧ E⊆F ∧ lnCard F ≤ log (L N:ℝ)+lnCard E ∧
      ∀ x∈E, ∀ y∈E, lp F x ≤ lp F y + log 2 := by
  let f := fun x => Nat.log 2 (plusLabels F x).card
  have hf : ∀ x∈F, f x ∈ Finset.range (L N) := by
    intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (b:=2) ((plus_card_le x).trans hn)))
  obtain ⟨j,_,he,hc⟩ := large_fiber F _ hF f hf
  let _ : DecidablePred (fun a => f a = j) := fun _ => Classical.propDecidable _
  rw [Finset.card_range] at hc
  refine ⟨_,he,Finset.filter_subset _ _,log_factor hF he (L_pos N) hc,?_⟩
  intro x hx y hy
  have hxy : f x = f y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have ha := (L_log_bounds (plus_nonempty hF x).card_pos).2
  have hb := (L_log_bounds (plus_nonempty hF y).card_pos).1
  unfold L at ha
  unfold f at hxy
  rw [hxy,Nat.cast_add,Nat.cast_one] at ha
  unfold lp lnCard
  linarith

lemma pay_star [Fintype ι] {F D:Finset (ι→ℝ)} (hD:D.Nonempty) (hDF:D⊆F)
    (P:Finset ι) {N:ℕ} (hn:F.card≤N) {m a b A B c e : ℝ}
    (hm:∀ x∈F,localLog F x≤m) (hA:0≤A) (hB:0≤B)
    (hp:GrowthHyp (SideP P) A c N) (hq:GrowthHyp (SideN P) B e N)
    (hr:lnCard (rows (splitSet P D))≤a) (hl:lnCard (cols (splitSet P D))≤b) :
    A*(lnCard D-b-R N)+B*(lnCard D-a-R N)-c-e-log 2/2 ≤ m := by
  have hs := splitSet_nonempty P hD
  have hc : (splitSet P D).card ≤ N := by rw [splitSet_card];exact (Finset.card_le_card hDF).trans hn
  obtain ⟨z,hz,hg⟩ := local_product_growth _ hs hc hA hB hp hq
  have ht := hg.trans (split_local_upper hD hDF P m hm z hz)
  have hL : (1:ℝ)≤L N := by exact_mod_cast L_pos N
  have hu : log (12*(L N:ℝ)) ≤ R N := by
    unfold R Z
    apply Real.log_le_log <;> linarith
  have hv : log 4 ≤ R N := by
    unfold R Z
    apply Real.log_le_log <;> linarith
  have hh : lnCard (splitSet P D)=lnCard D := by simp [lnCard,splitSet_card]
  rw [hh] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add hl hu) hA,
    mul_le_mul_of_nonneg_left (add_le_add hr hv) hB]

theorem moving_lower (N d:ℕ) (hd:0<d) :
    ∀ (ι:Type) [Fintype ι], Fintype.card ι=d → GrowthHyp ι (rate d) (fee d N) N := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ι inst he F hF hn
    obtain ⟨z,hz,hm⟩ := F.exists_max_image (localLog F) hF
    refine ⟨z,hz,?_⟩
    obtain ⟨E,hE,hEF,hs,hb⟩ := common_band F hF hn
    obtain ⟨P,⟨x,hx,D,hD,hDE,hds,hxy⟩,⟨y,hy,T,hT,hTE,hts,hyx⟩⟩ := two_stars E hE
    rw [he] at hds hts
    have hsize (U:Finset (ι→ℝ)) (hu:U.Nonempty) (hh:E.card≤2^d*U.card) :
        lnCard F-d*log 2-R N ≤ lnCard U := by
      have hh' := log_factor hE hu (by positivity : 0<(2:ℕ)^d) hh
      rw [log_nat_pow 2 (by decide),Nat.cast_ofNat] at hh'
      linarith only [hh',hs,R_eq N,half_log]
    have hd₁ := hsize D hD hds
    have ht₁ := hsize T hT hts
    have hdf := hDE.trans hEF
    have htf := hTE.trans hEF
    have hlow : ∀ u∈D,∀ i∈P,u i≤x i := by
      intro u hu i hi
      rw [←hxy u hu] at hi
      exact (Finset.mem_filter.mp hi).2
    have hhigh : ∀ u∈D,∀ i∉P,x i≤u i := by
      intro u hu i hi
      exact le_of_not_ge (fun h => hi (by rw [←hxy u hu];simp [signType,h]))
    have hlow' : ∀ u∈T,∀ i∈P,y i≤u i := by
      intro u hu i hi
      rw [←hyx u hu] at hi
      exact (Finset.mem_filter.mp hi).2
    have hhigh' : ∀ u∈T,∀ i∉P,u i≤y i := by
      intro u hu i hi
      exact le_of_not_ge (fun h => hi (by rw [←hyx u hu];simp [signType,h]))
    have dr : lnCard (rows (splitSet P D)) ≤ lp F x :=
      lnCard_le_of_card_le (rows_nonempty (splitSet_nonempty P hD)) (row_split_bound_plus hdf P x hlow)
    have dc : lnCard (cols (splitSet P D)) ≤ lm F x :=
      lnCard_le_of_card_le (cols_nonempty (splitSet_nonempty P hD)) (col_split_bound_minus hdf P x hhigh)
    have tr : lnCard (rows (splitSet P T)) ≤ lm F y :=
      lnCard_le_of_card_le (rows_nonempty (splitSet_nonempty P hT)) (row_split_bound_minus htf P y hlow')
    have tc : lnCard (cols (splitSet P T)) ≤ lp F y :=
      lnCard_le_of_card_le (cols_nonempty (splitSet_nonempty P hT)) (col_split_bound_plus htf P y hhigh')
    have h₁ : lm F x+lp F y ≤ 2*localLog F z+log 2 := by
      have hh := hm x (hEF hx)
      unfold localLog at hh ⊢
      linarith only [hh,hb y hy x hx]
    have h₂ : lp F x+lm F y ≤ 2*localLog F z+log 2 := by
      have hh := hm y (hEF hy)
      unfold localLog at hh ⊢
      linarith only [hh,hb x hx y hy]
    have htriv : rate d*lnCard F ≤ lnCard F := by
      simpa using mul_le_mul_of_nonneg_right (rate_range d).2 (lnCard_nonneg hF)
    let p := Fintype.card (SideP P)
    let q := Fintype.card (SideN P)
    have hd' : p+q=d := (split_dims P).trans he
    by_cases hp : p=0
    · have : IsEmpty (SideP P) := Fintype.card_eq_zero_iff.mp hp
      have heq (U:Finset (ι→ℝ)) : lnCard (cols (splitSet P U))=lnCard U := by
        unfold lnCard;rw [pure,splitSet_card]
      rw [heq] at dc tc
      linarith only [dc,tc,h₁,hd₁,ht₁,htriv,fee_low hd N,R_ge_log2 N,R_nonneg N]
    by_cases hq : q=0
    · have : IsEmpty (SideN P) := Fintype.card_eq_zero_iff.mp hq
      have heq (U:Finset (ι→ℝ)) : lnCard (rows (splitSet P U))=lnCard U := by
        unfold lnCard;rw [pure',splitSet_card]
      rw [heq] at dr tr
      linarith only [dr,tr,h₂,hd₁,ht₁,htriv,fee_low hd N,R_ge_log2 N,R_nonneg N]
    have ha : 0 ≤ rate p := by linarith [(rate_range p).1]
    have hc : 0 ≤ rate q := by linarith [(rate_range q).1]
    have gp := ih p (by omega) (by omega) (SideP P) rfl
    have gq := ih q (by omega) (by omega) (SideN P) rfl
    have hD' := pay_star hD hdf P hn hm ha hc gp gq dr dc
    have hT' := pay_star hT htf P hn hm ha hc gp gq tr tc
    apply fee_balance (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq) hd' (lnCard_nonneg hF)
    let V := 2*(lnCard F-localLog F z-d*log 2-3*R N)
    have va : V ≤ (lnCard D-lm F x-R N)+(lnCard T-lp F y-R N) := by
      unfold V;linarith only [hd₁,ht₁,h₁,R_ge_log2 N,R_nonneg N]
    have vb : V ≤ (lnCard D-lp F x-R N)+(lnCard T-lm F y-R N) := by
      unfold V;linarith only [hd₁,ht₁,h₂,R_ge_log2 N,R_nonneg N]
    unfold V at va vb
    linarith only [hD',hT',mul_le_mul_of_nonneg_left va ha,mul_le_mul_of_nonneg_left vb hc]

#print axioms moving_lower
end
end Erdos539Sharp
