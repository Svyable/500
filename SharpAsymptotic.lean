/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Explicit elementary conversion to the square-root logarithmic correction.
-/
module
public import SharpAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical

def BigS : ℝ := (12000000:ℝ)^8

lemma log2_bounds : (1/2:ℝ)≤Real.log 2 ∧ Real.log 2≤1 := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hn := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv] at hn
  constructor <;> linarith

lemma bigS_ge_one : 1≤BigS := by norm_num [BigS]

lemma log_fourth_bound {x y:ℝ} (hx:0<x) (hy:0<y) (h:x≤y^4) :
    Real.log x≤4*y := by
  have hh := Real.log_le_log hx h
  rw [Real.log_pow] at hh
  norm_num at hh
  have hlog := Real.log_le_sub_one_of_pos hy
  linarith

lemma eighth_root (s:ℝ) (hs:0≤s) :
    ∃ v:ℝ,0≤v ∧ v^8=s ∧ v^4=Real.sqrt s := by
  let r := Real.sqrt (Real.sqrt s)
  let v := Real.sqrt r
  have hr : 0≤r := Real.sqrt_nonneg _
  have hv : 0≤v := Real.sqrt_nonneg _
  have h₂ : v^2=r := Real.sq_sqrt hr
  have h₄ : v^4=Real.sqrt s := by
    calc
      v^4=(v^2)^2 := by ring
      _=r^2 := by rw [h₂]
      _=Real.sqrt s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h₈ : v^8=s := by
    calc
      v^8=(v^4)^2 := by ring
      _=(Real.sqrt s)^2 := by rw [h₄]
      _=s := Real.sq_sqrt hs
  exact ⟨v,hv,h₈,h₄⟩

lemma scalar_input_bound {d:ℕ} (hd:0<d) {s t B:ℝ} (hs:0≤s) (ht:0≤t)
    (hB:0≤B)
    (hin:delta d*s≤(17*alpha d+1/2)*t+
      32*(d:ℝ)*Real.log 2+32*(Real.log (2*(d:ℝ))/Real.log 2)*B) :
    s≤70*(d:ℝ)*t+128*(d:ℝ)^2+256*(d:ℝ)*Real.log (2*(d:ℝ))*B := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hA := alpha_bounds hd
  have hδ := mul_le_mul_of_nonneg_right (delta_lower hd) hs
  have hscale := mul_le_mul_of_nonneg_left (hδ.trans hin)
    (show 0≤4*(d:ℝ) by positivity)
  have heq : 4*(d:ℝ)*(1/(4*(d:ℝ))*s)=s := by field_simp [hdR.ne']
  rw [heq] at hscale
  have ht₁ : (17*alpha d+1/2)*t≤(35/2)*t :=
    mul_le_mul_of_nonneg_right (by linarith) ht
  have ht₂ : 32*(d:ℝ)*Real.log 2≤32*(d:ℝ) := by
    have h := mul_le_mul_of_nonneg_left log2_bounds.2
      (show 0≤32*(d:ℝ) by positivity)
    simpa using h
  have hlog : 0≤Real.log (2*(d:ℝ)) := Real.log_nonneg (by linarith)
  have hdiv : Real.log (2*(d:ℝ))/Real.log 2≤2*Real.log (2*(d:ℝ)) := by
    apply (div_le_iff₀ log2_pos).mpr
    nlinarith [mul_nonneg hlog (show 0≤2*Real.log 2-1 by linarith [log2_bounds.1])]
  have ht₃ : 32*(Real.log (2*(d:ℝ))/Real.log 2)*B≤
      64*Real.log (2*(d:ℝ))*B := by
    have h := mul_le_mul_of_nonneg_left hdiv (show (0:ℝ)≤32 by norm_num)
    have h' := mul_le_mul_of_nonneg_right h hB
    nlinarith
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht₁ ht₂) ht₃)
    (show 0≤4*(d:ℝ) by positivity)
  nlinarith [hscale,hh]

-- Uniform scalar estimate; B is the logarithmic regularization term of the
-- actual weak-PFR subset. Its upper bound is supplied from the real cardinals.
theorem scalar_sqrtlog {d:ℕ} (hd:0<d) {s t B:ℝ}
    (hs:BigS≤s) (ht:0≤t) (hsmall:t<Real.sqrt s)
    (hdim:(d:ℝ)≤80*t+1) (hB:0≤B) (hBup:B≤Real.log (96*s))
    (hin:delta d*s≤(17*alpha d+1/2)*t+
      32*(d:ℝ)*Real.log 2+32*(Real.log (2*(d:ℝ))/Real.log 2)*B) :
    Real.sqrt s/4000≤t := by
  have hs₁ : 1≤s := bigS_ge_one.trans hs
  have hs₀ : 0≤s := by linarith
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hr := Real.sqrt_nonneg s
  have hsq := Real.sq_sqrt hs₀
  have hr₁ : 1≤Real.sqrt s := by
    simpa using Real.sqrt_le_sqrt hs₁
  obtain ⟨v,hv,hv₈,hv₄⟩ := eighth_root s hs₀
  have hvbig : (12000000:ℝ)≤v := by
    by_contra h
    have hh := pow_lt_pow_left₀ (lt_of_not_ge h) hv (by decide : (8:ℕ)≠0)
    unfold BigS at hs
    rw [hv₈] at hh
    linarith
  have hdim' : (d:ℝ)≤81*(t+1) := by linarith
  have hdimV : (d:ℝ)≤81*v^4 := by
    rw [hv₄]
    linarith
  have hbound := scalar_input_bound hd hs₀ ht hB hin
  have hpart₁ : (d:ℝ)*t≤81*(t+1)^2 := by
    have h := mul_le_mul_of_nonneg_right hdim' ht
    nlinarith [show 0≤t+1 by linarith]
  have hpart₂ : (d:ℝ)^2≤81^2*(t+1)^2 := by
    have h := pow_le_pow_left₀ hdR.le hdim' 2
    nlinarith
  have hmain : 70*(d:ℝ)*t+128*(d:ℝ)^2≤1000000*(t+1)^2 := by
    nlinarith [hpart₁,hpart₂,sq_nonneg (t+1)]
  have hdlog : Real.log (2*(d:ℝ))≤16*v := by
    have h : 2*(d:ℝ)≤(4*v)^4 := by
      nlinarith [hdimV,show 0≤v^4 by positivity]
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
  have hlogn : 0≤Real.log (2*(d:ℝ)) := by
    apply Real.log_nonneg
    have hh : (1:ℝ)≤d := by exact_mod_cast hd
    linarith
  have hcross : 256*(d:ℝ)*Real.log (2*(d:ℝ))*B≤6000000*v^7 := by
    have h₁ := mul_le_mul_of_nonneg_right hdimV hlogn
    have h₂ := mul_le_mul_of_nonneg_left hdlog (show 0≤81*v^4 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hB
    have h₄ := mul_le_mul_of_nonneg_left hBlog (show 0≤81*v^4*(16*v) by positivity)
    have h₅ := mul_le_mul_of_nonneg_left (h₃.trans h₄) (show (0:ℝ)≤256 by norm_num)
    nlinarith [h₅,show 0≤v^7 by positivity]
  have htail : 6000000*v^7≤s/2 := by
    rw [←hv₈,show v^8=v*v^7 by ring]
    have hh := mul_le_mul_of_nonneg_right hvbig (show 0≤v^7 by positivity)
    linarith
  have hsum : s≤2000000*(t+1)^2 := by linarith [hbound,hmain,hcross,htail]
  have hroot : Real.sqrt s≤2000*(t+1) := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hnon : 0≤2000*(t+1) := by positivity
    have hh := pow_lt_pow_left₀ hlt hnon (by decide : (2:ℕ)≠0)
    rw [hsq] at hh
    nlinarith [hsum,sq_nonneg (t+1)]
  have hrootbig : 4000≤Real.sqrt s := by
    rw [←hv₄]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤12000000) hvbig 4
    norm_num at hh
    linarith
  linarith

lemma Z_bound_from_log {n:ℕ} (hn:0<n) {s:ℝ} (hs:1≤s)
    (h:Real.log (n:ℝ)≤2*s) : R n≤Real.log (96*s) := by
  have hlog := (L_log_bounds hn).1
  have hl : (Nat.log 2 n:ℝ)≤4*s := by
    nlinarith [mul_nonneg (show 0≤(Nat.log 2 n:ℝ) by positivity)
      (show 0≤Real.log 2-1/2 by linarith [log2_bounds.1])]
  have hL : (L n:ℝ)≤5*s := by
    unfold L
    push_cast
    linarith
  unfold R
  apply Real.log_le_log (Z_pos n)
  unfold Z
  linarith

end
end Erdos539Sharp
