/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
Modifications Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Retains the exact dimension estimate in Jaime Nistal's earlier logarithmic-scale
proof (Apache-2.0, 09e61b4); geometry and compression are Nistal's.
-/
module
public import SharpNumber
@[expose] public section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators Pointwise
local instance (priority := 10000) improvedZDecEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _
local instance (priority := 10000) improvedRDecEq (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _

theorem scalar_sqrtlog_30 {d:ℕ} (hd:0<d) {s t B:ℝ}
    (hs:BigS≤s) (ht:0≤t) (hsmall:t<Real.sqrt s)
    (hdim:(d:ℝ)≤2+2*t/Real.log 2) (hB:0≤B) (hBup:B≤Real.log (96*s))
    (hin:delta d*s≤(3/2)*t+2+
      32*(d:ℝ)*Real.log 2+32*(Real.log (2*(d:ℝ))/Real.log 2)*B) :
    Real.sqrt s/30≤t := by
  have hs₁ : 1≤s := bigS_ge_one.trans hs
  have hs₀ : 0≤s := by linarith
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hr := Real.sqrt_nonneg s
  have hsq := Real.sq_sqrt hs₀
  have hr₁ : 1≤Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs₁
  obtain ⟨v,hv,hv₈,hv₄⟩ := eighth_root s hs₀
  have hvbig : (12000000:ℝ)≤v := by
    by_contra h
    have hh := pow_lt_pow_left₀ (lt_of_not_ge h) hv (by decide : (8:ℕ)≠0)
    unfold BigS at hs
    rw [hv₈] at hh
    linarith
  have hdimLog : (d:ℝ)*Real.log 2≤2*Real.log 2+2*t := by
    have hh := mul_le_mul_of_nonneg_right hdim log2_pos.le
    rwa [add_mul, div_mul_cancel₀ _ log2_pos.ne'] at hh
  have hlog2 : (2/3:ℝ)≤Real.log 2 := by
    have hh := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
    norm_num at hh ⊢
    exact hh
  have hdivdim : (d:ℝ)≤2+3*t := by
    have hh : 2*t/Real.log 2≤3*t := by
      apply (div_le_iff₀ log2_pos).mpr
      nlinarith [mul_nonneg ht (show 0≤3*Real.log 2-2 by linarith)]
    linarith
  have hdim' : (d:ℝ)≤3*(t+1) := by linarith
  have hcost : 32*(d:ℝ)*Real.log 2≤64+64*t := by linarith [log2_bounds.2]
  have hlog : 0≤Real.log (2*(d:ℝ)) := Real.log_nonneg (by linarith)
  have hdiv : Real.log (2*(d:ℝ))/Real.log 2≤2*Real.log (2*(d:ℝ)) := by
    apply (div_le_iff₀ log2_pos).mpr
    nlinarith [mul_nonneg hlog (show 0≤2*Real.log 2-1 by linarith [log2_bounds.1])]
  have hterm : 32*(Real.log (2*(d:ℝ))/Real.log 2)*B≤
      64*Real.log (2*(d:ℝ))*B := by
    have hh := mul_le_mul_of_nonneg_right hdiv hB
    linarith
  have hδ := mul_le_mul_of_nonneg_right (delta_lower hd) hs₀
  have hscale := mul_le_mul_of_nonneg_left (hδ.trans hin)
    (show 0≤4*(d:ℝ) by positivity)
  have heq : 4*(d:ℝ)*(1/(4*(d:ℝ))*s)=s := by field_simp [hdR.ne']
  rw [heq] at hscale
  have hR : (3/2:ℝ)*t+2+32*(d:ℝ)*Real.log 2+
         32*(Real.log (2*(d:ℝ))/Real.log 2)*B ≤
         66*(t+1)+64*Real.log (2*(d:ℝ))*B := by linarith
  have hRnon : 0≤66*(t+1)+64*Real.log (2*(d:ℝ))*B := by positivity
  have hab := mul_le_mul_of_nonneg_left hR (show 0≤4*(d:ℝ) by positivity)
  have hbc := mul_le_mul_of_nonneg_right
      (show 4*(d:ℝ)≤12*(t+1) by linarith) hRnon
  have hbound : s≤792*(t+1)^2+768*(t+1)*Real.log (2*(d:ℝ))*B := by
    calc
      s ≤ 12*(t+1)*(66*(t+1)+64*Real.log (2*(d:ℝ))*B) := hscale.trans (hab.trans hbc)
      _ = _ := by ring
  have hdimV : (d:ℝ)≤8*v^4 := by rw [hv₄]; linarith
  have htV : t+1≤2*v^4 := by rw [hv₄]; linarith
  have hdlog : Real.log (2*(d:ℝ))≤16*v := by
    have h : 2*(d:ℝ)≤(4*v)^4 := by nlinarith [hdimV,show 0≤v^4 by positivity]
    have hh := log_fourth_bound (show 0<2*(d:ℝ) by positivity)
      (show 0<4*v by positivity) h
    linarith
  have hBlog : B≤16*v^2 := by
    have h : 96*s≤(4*v^2)^4 := by
      rw [←hv₈]
      nlinarith [show 0≤v^8 by positivity]
    have hh := log_fourth_bound (show 0<96*s by positivity)
      (show 0<4*v^2 by positivity) h
    linarith
  have hcross : 768*(t+1)*Real.log (2*(d:ℝ))*B≤393216*v^7 := by
    have h₁ := mul_le_mul_of_nonneg_right htV hlog
    have h₂ := mul_le_mul_of_nonneg_left hdlog (show 0≤2*v^4 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hB
    have h₄ := mul_le_mul_of_nonneg_left hBlog (show 0≤2*v^4*(16*v) by positivity)
    have h₅ := mul_le_mul_of_nonneg_left (h₃.trans h₄) (show (0:ℝ)≤768 by norm_num)
    nlinarith only [h₅]
  have htail : 393216*v^7≤s/20 := by
    rw [←hv₈,show v^8=v*v^7 by ring]
    have hh := mul_le_mul_of_nonneg_right hvbig (show 0≤v^7 by positivity)
    linarith
  have hsum : s≤834*(t+1)^2 := by linarith only [hbound,hcross,htail,sq_nonneg (t+1)]
  have hroot : Real.sqrt s≤29*(t+1) := by
    by_contra h
    have hh := pow_lt_pow_left₀ (lt_of_not_ge h) (show 0≤29*(t+1) by positivity)
      (by decide : (2:ℕ)≠0)
    rw [hsq] at hh
    nlinarith only [hh,hsum,sq_nonneg (t+1)]
  have hrootbig := bigS_sqrt_large hs
  linarith only [hroot,hrootbig]

/-- Actual positive-integer cofactor lower bound, on the logarithmic scale. -/
theorem positive_cofactor_log_60 (A:Finset ℕ) (hA:∀a∈A,0<a)
    (hbig:BigS≤lnCard A) :
    lnCard A/2+Real.sqrt (lnCard A)/60≤lnCard (cofactors A) := by
  have hAn : A.Nonempty := Finset.card_pos.mp (by
    by_contra h
    have hz : A.card=0 := by omega
    unfold lnCard at hbig
    simp [hz] at hbig
    have := bigS_ge_one
    linarith)
  let F := expSet A
  have hcF : F.card=A.card := expSet_card A hA
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hcF];exact hAn.card_pos)
  let n : ℝ := A.card
  let Q : ℝ := (cofactors A).card
  have hn : 0<n := card_pos_real hAn
  have hQ : 0<Q := card_pos_real (cofactors_nonempty hAn)
  let K : ℝ := Q^2/n
  have hdiff : ((intDiff F).card:ℝ)≤Q^2 := by
    unfold Q
    exact_mod_cast (intDiff_card_upper F).trans
      (Nat.pow_le_pow_left (exp_posdiff_card_le A hA) 2)
  have hnQ : n≤Q^2 := by
    have hh : (F.card:ℝ)≤(intDiff F).card := by exact_mod_cast intDiff_card_lower F hF
    rw [hcF] at hh
    exact hh.trans hdiff
  have hK : 1≤K := (le_div_iff₀ hn).mpr (by simpa using hnQ)
  have hKp : 0<K := by linarith
  have hDiffK : ((intDiff F).card:ℝ)≤K*F.card := by
    rw [hcF]
    have h : K*n=Q^2 := by unfold K;field_simp [hn.ne']
    change _≤K*n
    rwa [h]
  let s := Real.log n
  let t := Real.log K
  have hs : BigS≤s := hbig
  have hs₁ : 1≤s := bigS_ge_one.trans hs
  have ht : 0≤t := Real.log_nonneg hK
  have hlogQ : Real.log Q=(s+t)/2 := by
    unfold t K
    rw [Real.log_div (by positivity) hn.ne',Real.log_pow]
    norm_num
    unfold s
    ring
  have hrootbig := bigS_sqrt_large hs
  have hrootn := Real.sqrt_nonneg s
  have hroot2 := Real.sq_sqrt (show 0≤s by linarith)
  suffices hT : Real.sqrt s/30≤t by
    change s/2+Real.sqrt s/60≤Real.log Q
    rw [hlogQ]
    linarith
  by_cases hTbig:Real.sqrt s≤t+1
  · linarith
  obtain ⟨I,hI,hsize⟩ := small_projection F hF hK hDiffK
  let B := F.image (restrictReal I)
  have hB : B.Nonempty := hF.image _
  have hBsize : n≤4*K*B.card := by
    rw [hcF] at hsize
    exact hsize.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast masked_card_le_restrict F I) (by positivity))
  have hBn : B.card≤A.card := by rw [←hcF];exact Finset.card_image_le
  have hBdiff : (posDiff B).card≤(cofactors A).card :=
    (posDiff_restrict_card_le F I).trans (exp_posdiff_card_le A hA)
  have hBlog : s-t-Real.log 4≤lnCard B := by
    have h := Real.log_le_log hn hBsize
    rw [Real.log_mul (by positivity) (by exact_mod_cast hB.card_pos.ne'),
        Real.log_mul (by norm_num) hKp.ne'] at h
    unfold s t lnCard
    linarith
  let d := Fintype.card (SideP I)
  have hdI : d=I.card := Fintype.card_coe _
  by_cases hd0:d=0
  · have hEmpty : IsEmpty (SideP I) := Fintype.card_eq_zero_iff.mp hd0
    have hB1 : B.card=1 := by
      obtain ⟨b,hb⟩ := hB
      have h : B={b} := by
        ext v
        simp only [Finset.mem_singleton]
        exact ⟨fun _↦funext fun i↦(hEmpty.false i).elim,fun e↦e.symm ▸ hb⟩
      simp [h]
    unfold lnCard at hBlog
    rw [hB1,Nat.cast_one,Real.log_one,log4_eq] at hBlog
    nlinarith [log2_bounds.2]
  have hd : 0<d := Nat.pos_of_ne_zero hd0
  have hdim : (d:ℝ)≤2+2*t/Real.log 2 := by
    rw [hdI]
    exact hI
  obtain ⟨b,hb,hgrowth⟩ := growth_dimension d (SideP I) rfl hd B hB
  have hupper : localLog B b≤Real.log Q :=
    (local_le_posDiff hb).trans (lnCard_le_of_card_le (pd_nonempty hB) hBdiff)
  have hAlpha := alpha_bounds hd
  have hmul := mul_le_mul_of_nonneg_left hBlog (show 0≤alpha d by linarith [hAlpha.1])
  have hin : delta d*s≤(3/2)*t+2+
      32*(d:ℝ)*Real.log 2+32*(Real.log (2*(d:ℝ))/Real.log 2)*R B.card := by
    rw [hlogQ] at hupper
    have hG := hgrowth.trans hupper
    have hcost : alpha d*Real.log 4≤2*alpha d := by
      rw [log4_eq]
      have hh := mul_le_mul_of_nonneg_left
        (show 2*Real.log 2≤2 by linarith [log2_bounds.2])
        (show 0≤alpha d by linarith [hAlpha.1])
      linarith
    have htA := mul_le_mul_of_nonneg_right hAlpha.2 ht
    unfold alpha at hG hmul hAlpha hcost htA
    unfold loss at hG
    linarith [hAlpha.2]
  have hlogB : Real.log (B.card:ℝ)≤2*s := by
    have hh := log_nat_le hB.card_pos hBn
    change Real.log (B.card:ℝ)≤s at hh
    linarith
  have hsmall : t+1<Real.sqrt s := lt_of_not_ge hTbig
  have hscalar := scalar_sqrtlog_30 hd hs ht (by linarith : t<Real.sqrt s) hdim (R_nonneg B.card) (Z_bound_from_log hB.card_pos hs₁ hlogB) hin
  linarith


#print axioms scalar_sqrtlog_30
#print axioms positive_cofactor_log_60
end
end Erdos539Sharp

