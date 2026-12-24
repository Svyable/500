/-
Copyright 2026 Sven Hardy Benson.
Released under Apache-2.0.
The unequal-exponent DRC calculation strengthens the symmetric exponent
recurrence in Kenta Kitamura's Erdos539SqrtLean4Web (2026).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos539Quantitative
noncomputable section

def delta (d : ℕ) : ℝ := 1 / (2 * 11 ^ (d-1))
def alpha (d : ℕ) : ℝ := 1/2 + delta d
def R (a b k : ℝ) : ℝ := k*a+b
def T (a b k : ℝ) : ℝ := 1+(2*k-1)*a+(1+1/k)*b

lemma delta_pos (d : ℕ) : 0 < delta d := by unfold delta; positivity
lemma delta_le_half (d : ℕ) : delta d ≤ 1/2 := by
  unfold delta
  have h : (1:ℝ)≤11^(d-1) := one_le_pow₀ (by norm_num)
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  linarith
lemma alpha_bounds (d : ℕ) : (1:ℝ)/2 < alpha d ∧ alpha d ≤ 1 := by
  unfold alpha
  constructor <;> linarith [delta_pos d,delta_le_half d]

lemma delta_split {l r : ℕ} (hl : 0<l) (hr : 0<r) :
    delta (l+r) = 2*delta l * delta r / 11 := by
  unfold delta
  have h : l+r-1=(l-1)+(r-1)+1 := by omega
  rw [h,pow_succ,pow_add]
  field_simp

lemma choose_parameter {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    ∃ k : ℕ, 2≤k ∧ 2≤s*k ∧ s*k≤3 := by
  let k := ⌈2/s⌉₊
  have hlow : 2/s ≤ (k:ℝ) := Nat.le_ceil _
  have hup : (k:ℝ) < 2/s+1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (2:ℝ)≤2/s := (le_div_iff₀ hs).mpr (by linarith)
  refine ⟨k,by exact_mod_cast h2.trans hlow,?_,?_⟩
  · nlinarith [(div_le_iff₀ hs).mp hlow]
  · have h := (lt_div_iff₀ hs).mp (show (k:ℝ)-1 < 2/s by linarith)
    nlinarith

/-- The key asymmetric update: the excess over one half is multiplicative,
not squared at the worst dimension. -/
theorem unequal_step {a b k u v : ℝ}
    (hu : 0<u) (hv : 0<v) (hu1 : u≤1/2) (hv1 : v≤1/2)
    (ha : a=1/2+u) (hb : b=1/2+v)
    (hk : 2≤k) (hlo : 2≤(u+v)*k) (hhi : (u+v)*k≤3) :
    1≤T a b k ∧ 0≤R a b k ∧ R a b k≤T a b k ∧
      (1/2+2*u*v/11)*T a b k≤R a b k := by
  have hk0 : 0<k := by linarith
  have hinv : 0≤1/k := by positivity
  have hki : (1:ℝ)/k≤1/2 := by
    apply (div_le_div_iff₀ hk0 (by norm_num)).2; linarith
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have ha1 : a≤1 := by linarith
  have hb1 : b≤1 := by linarith
  have hT1 : 1≤T a b k := by unfold T; nlinarith [mul_nonneg (show 0≤2*k-1 by linarith) ha0.le,mul_nonneg (show 0≤1+1/k by positivity) hb0.le]
  have hR0 : 0≤R a b k := by unfold R; positivity
  have hRT : R a b k≤T a b k := by
    unfold R T
    nlinarith [mul_nonneg (show 0≤k-1 by linarith) ha0.le,mul_nonneg hinv hb0.le]
  let s := u+v
  let t := s*k
  have hs : 0<s := add_pos hu hv
  have hs1 : s≤1 := by dsimp [s]; linarith
  have ht0 : 0<t := mul_pos hs hk0
  have ht2 : 2≤t := hlo
  have ht3 : t≤3 := hhi
  have hsign : s*(1-a+b)≤1 := by
    dsimp [s]
    rw [ha,hb]
    nlinarith [sq_nonneg (u-1/2),
      mul_nonneg (show 0≤1/2-v by linarith) (show 0≤3/2+v by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hsign ht0.le
  have h2 := mul_le_mul_of_nonneg_right ha1 (show 0≤2*t^2 by positivity)
  have hs2 : s^2≤1 := by nlinarith [mul_nonneg (show 0≤1-s by linarith) (show 0≤1+s by linarith)]
  have h3 : b*s^2≤1 := by nlinarith [mul_le_mul_of_nonneg_right hb1 (sq_nonneg s)]
  have hquad : 2*t^2+t+1≤11*(t-1) := by
    nlinarith [mul_nonneg (show 0≤t-2 by linarith) (show 0≤3-t by linarith)]
  have hident : s^2*k*T a b k=t*s*(1-a+b)+2*a*t^2+b*s^2 := by
    dsimp [t,T]
    field_simp
    ring
  have hcap : s^2*k*T a b k≤11*(t-b) := by
    rw [hident]
    nlinarith only [h1,h2,h3,hquad,hb1]
  have huv : 4*u*v≤s^2 := by dsimp [s]; nlinarith [sq_nonneg (u-v)]
  have hprod := mul_le_mul_of_nonneg_right huv (mul_nonneg hk0.le (by linarith : 0≤T a b k))
  have hdiff : k*(2*R a b k-T a b k)=t-b := by
    dsimp [R,T,t,s]
    rw [ha,hb]
    field_simp
    ring
  have hmain : 4*u*v*T a b k≤11*(2*R a b k-T a b k) := by
    refine le_of_mul_le_mul_left ?_ hk0
    nlinarith only [hprod,hcap,hdiff]
  exact ⟨hT1,hR0,hRT,by nlinarith only [hmain]⟩

/-- Logarithmic version of the fixed-coordinate-size recurrence,
with a simple dimension-square loss. -/
theorem log_step {l r : ℕ} (hl : 0<l) (hr : 0<r)
    {n q : ℝ} (hn : 0≤n)
    (h : ∀ k : ℕ, 2≤k →
      T (alpha l) (alpha r) k * q ≥
        R (alpha l) (alpha r) k * n -
        ((l+r:ℕ) * R (alpha l) (alpha r) k +
          alpha l+alpha r+2*((l:ℝ)^2+(r:ℝ)^2))*Real.log 2) :
    alpha (l+r)*n-2*((l+r:ℕ):ℝ)^2*Real.log 2≤q := by
  obtain ⟨k,hk,hlo,hhi⟩ := choose_parameter
    (add_pos (delta_pos l) (delta_pos r)) (by linarith [delta_le_half l,delta_le_half r])
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  obtain ⟨hT,hR,hRT,hgain⟩ := unequal_step (delta_pos l) (delta_pos r)
    (delta_le_half l) (delta_le_half r) rfl rfl hk' hlo hhi
  rw [←delta_split hl hr,←alpha] at hgain
  change 1≤T (alpha l) (alpha r) k at hT
  change 0≤R (alpha l) (alpha r) k at hR
  change R (alpha l) (alpha r) k≤T (alpha l) (alpha r) k at hRT
  change alpha (l+r)*T (alpha l) (alpha r) k≤R (alpha l) (alpha r) k at hgain
  have hcost : 2*((l+r:ℕ):ℝ)^2 ≥
    ((l+r:ℕ):ℝ)+alpha l+alpha r+2*((l:ℝ)^2+(r:ℝ)^2) := by
    have hL : (1:ℝ)≤l := by exact_mod_cast hl
    have hR' : (1:ℝ)≤r := by exact_mod_cast hr
    push_cast
    nlinarith [mul_nonneg (show 0≤(l:ℝ)-1 by linarith) (show 0≤(r:ℝ)-1 by linarith),
      (alpha_bounds l).2,(alpha_bounds r).2]
  have hcost' : ((l+r:ℕ):ℝ) * R (alpha l) (alpha r) k +
      alpha l+alpha r+2*((l:ℝ)^2+(r:ℝ)^2) ≤
      2*((l+r:ℕ):ℝ)^2*T (alpha l) (alpha r) k := by
    have ha := mul_le_mul_of_nonneg_left hRT (show 0≤((l+r:ℕ):ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_right hcost (show 0≤T (alpha l) (alpha r) k by linarith)
    have hc : 0≤alpha l+alpha r+2*((l:ℝ)^2+(r:ℝ)^2) := by
      have := (alpha_bounds l).1
      have := (alpha_bounds r).1
      positivity
    nlinarith [mul_nonneg hc (show 0≤T (alpha l) (alpha r) k-1 by linarith)]
  have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hgain hn
  have h2 := mul_le_mul_of_nonneg_right hcost' hlog
  have h3 := h k hk
  refine le_of_mul_le_mul_left ?_ (show 0<T (alpha l) (alpha r) k by linarith)
  nlinarith only [h1,h2,h3]

#print axioms unequal_step
#print axioms log_step
end
end Erdos539Quantitative
