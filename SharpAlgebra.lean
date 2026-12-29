/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
Modified by Sven Hardy Benson with AI assistance. See README for changes.
SPDX-License-Identifier: Apache-2.0
The dimension-sensitive exponent and the logarithmic loss ledger.
-/
module
public import SharpCore

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical

def delta (d : ℕ) : ℝ := 1/(4*(d:ℝ)-2)
def alpha (d : ℕ) : ℝ := 1/2+delta d

def loss (d n : ℕ) : ℝ :=
  (d:ℝ)*Real.log 2 +
    32*(Real.log (2*(d:ℝ))/Real.log 2)*R n

lemma log2_pos : 0<Real.log 2 := Real.log_pos (by norm_num)

lemma delta_pos {d : ℕ} (hd:0<d) : 0<delta d := by
  unfold delta
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  exact one_div_pos.mpr (by linarith)

lemma delta_upper {d : ℕ} (hd:0<d) : delta d≤1/(2*(d:ℝ)) := by
  unfold delta
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<2*(d:ℝ) := by positivity
  have hq : 0<4*(d:ℝ)-2 := by linarith
  exact one_div_le_one_div_of_le hp (by linarith)

lemma delta_lower {d : ℕ} (hd:0<d) : 1/(4*(d:ℝ))≤delta d := by
  unfold delta
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma alpha_bounds {d : ℕ} (hd:0<d) : 1/2≤alpha d ∧ alpha d≤1 := by
  have hp := delta_pos hd
  have hu := delta_upper hd
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  have hu' : 1/(2*(d:ℝ))≤1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold alpha
  constructor <;> linarith

lemma alpha_antitone {p q : ℕ} (hp:0<p) (hpq:p≤q) :
    alpha q≤alpha p := by
  have h : (1:ℝ)≤p := by exact_mod_cast hp
  have hpqr : (p:ℝ)≤q := by exact_mod_cast hpq
  unfold alpha delta
  have hh : 1/(4*(q:ℝ)-2)≤1/(4*(p:ℝ)-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

lemma alpha_one : alpha 1=1 := by norm_num [alpha,delta]

lemma alpha_le_two_thirds {d : ℕ} (hd:2≤d) : alpha d≤2/3 := by
  have h := alpha_antitone (by decide : 0<2) hd
  have he : alpha 2=2/3 := by norm_num [alpha,delta]
  rwa [he] at h

lemma loss_expand {d : ℕ} (hd:0<d) (n:ℕ) :
    loss d n=(d:ℝ)*Real.log 2+
      32*(Real.log (d:ℝ)/Real.log 2+1)*R n := by
  unfold loss
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hd.ne')]
  field_simp [log2_pos.ne']
  ring

lemma loss_ge {d : ℕ} (hd:0<d) (n:ℕ) : 32*R n≤loss d n := by
  rw [loss_expand hd]
  have hlog : 0≤Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hq : 0≤Real.log (d:ℝ)/Real.log 2 := div_nonneg hlog log2_pos.le
  have h := mul_nonneg hq (R_nonneg n)
  have h' := mul_nonneg (show (0:ℝ)≤d by positivity) log2_pos.le
  nlinarith

lemma loss_nonneg {d : ℕ} (hd:0<d) (n:ℕ) : 0≤loss d n :=
  (mul_nonneg (by norm_num : (0:ℝ)≤32) (R_nonneg n)).trans (loss_ge hd n)

lemma loss_size_mono {d m n : ℕ} (hd:0<d) (hmn:m≤n) : loss d m≤loss d n := by
  rw [loss_expand hd,loss_expand hd]
  have hlog : 0≤Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hc : 0≤32*(Real.log (d:ℝ)/Real.log 2+1) := by positivity
  linarith [mul_le_mul_of_nonneg_left (R_mono hmn) hc]

-- This is the unrooted surplus in the exponent recurrence.
def recSlack (p q : ℕ) : ℝ :=
  (3*alpha p+alpha q)/2-(1+2*alpha p)*alpha (p+q)

lemma recSlack_formula {p q : ℕ} (hp:0<p) (hq:0<q) :
    recSlack p q =
      ((4*(q:ℝ)-2)-(4*(p:ℝ)-2))*
        ((4*(q:ℝ)-2)-(4*(p:ℝ)-2)-2) /
        (2*(4*(p:ℝ)-2)*(4*(q:ℝ)-2)*(4*((p+q:ℕ):ℝ)-2)) := by
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have ha : 4*(p:ℝ)-2≠0 := ne_of_gt (by linarith)
  have hb : 4*(q:ℝ)-2≠0 := ne_of_gt (by linarith)
  have hc : 4*((p+q:ℕ):ℝ)-2≠0 := by push_cast;linarith
  unfold recSlack alpha delta
  field_simp [ha,hb,hc]
  push_cast
  ring

lemma recSlack_nonneg {p q : ℕ} (hp:0<p) (hpq:p≤q) :
    0≤recSlack p q := by
  have hq : 0<q := hp.trans_le hpq
  rw [recSlack_formula hp hq]
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hd' : (2:ℝ)≤(p+q:ℕ) := by exact_mod_cast (show 2≤p+q by omega)
  have ha : 0≤4*(p:ℝ)-2 := by linarith
  have hb : 0≤4*(q:ℝ)-2 := by linarith
  have hc : 0≤4*((p+q:ℕ):ℝ)-2 := by linarith
  apply div_nonneg _ (by positivity)
  rcases eq_or_lt_of_le hpq with he|hlt
  · subst q
    ring_nf
    exact le_rfl
  · have hgap : (p:ℝ)+1≤q := by exact_mod_cast (show p+1≤q by omega)
    exact mul_nonneg (by linarith) (by linarith)

lemma recSlack_unbalanced {p q : ℕ} (hp:0<p) (h : 2*p<q) :
    1/(128*(p:ℝ)) ≤ recSlack p q := by
  have hq : 0<q := by omega
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  have hq' : (2:ℝ)*(p:ℝ)+1≤q := by exact_mod_cast (show 2*p+1≤q by omega)
  let a : ℝ := 4*(p:ℝ)-2
  let b : ℝ := 4*(q:ℝ)-2
  let c : ℝ := 4*((p+q:ℕ):ℝ)-2
  have ha : 0<a := by unfold a;linarith
  have hb : 0<b := by unfold b;linarith
  have hc : 0<c := by unfold c;push_cast;linarith
  have hba : 2*a≤b := by unfold a b;linarith
  have hgap : 4≤b-a := by unfold a b;linarith
  have hcb : c≤2*b := by unfold b c;push_cast;linarith
  have hnum₁ : (b-a)^2/2≤(b-a)*(b-a-2) := by
    nlinarith [mul_nonneg (show 0≤b-a by linarith) (show 0≤b-a-4 by linarith)]
  have hnum₂ : b^2/8≤(b-a)^2/2 := by
    have h₁ : b/2≤b-a := by linarith
    have h₂ : 0≤b/2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤b-a+b/2 by linarith)]
  have hden₁ : 2*a*b*c≤2*a*b*(2*b) :=
    mul_le_mul_of_nonneg_left hcb (by positivity)
  have hden₂ : 2*a*b*(2*b)≤16*(p:ℝ)*b^2 := by
    have hh : a≤4*(p:ℝ) := by unfold a;linarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg b)]
  have hden := hden₁.trans hden₂
  have hscale := mul_le_mul_of_nonneg_left hden (show 0≤1/(128*(p:ℝ)) by positivity)
  have heq : (1/(128*(p:ℝ)))*(16*(p:ℝ)*b^2)=b^2/8 := by
    field_simp [show (p:ℝ)≠0 by positivity]
    ring
  rw [heq] at hscale
  rw [recSlack_formula hp hq]
  change 1/(128*(p:ℝ))≤(b-a)*(b-a-2)/(2*a*b*c)
  exact (le_div_iff₀ (by positivity)).mpr (hscale.trans (hnum₂.trans hnum₁))

lemma small_scale {d n:ℕ} (hd:0<d) (hn:0<n) (h:Real.log (n:ℝ)≤64*(d:ℝ)*R n) :
    alpha d*Real.log (n:ℝ)-loss d n≤Real.log (n:ℝ)/2 := by
  have ht : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hδ := mul_le_mul_of_nonneg_right (delta_upper hd) ht
  have h₁ := mul_le_mul_of_nonneg_left h (show 0≤1/(2*(d:ℝ)) by positivity)
  have heq : (1/(2*(d:ℝ)))*(64*(d:ℝ)*R n)=32*R n := by
    field_simp [show (d:ℝ)≠0 by positivity]
    ring
  rw [heq] at h₁
  unfold alpha
  nlinarith [hδ,h₁,loss_ge hd n]

lemma pure_scale {d n:ℕ} (hd:2≤d) (hn:0<n)
    (h:64*(d:ℝ)*R n<Real.log (n:ℝ)) {M:ℝ}
    (hM:3*Real.log (n:ℝ)/4-(d:ℝ)*Real.log 2/2-(d:ℝ)*R n/2≤M) :
    alpha d*Real.log (n:ℝ)-loss d n≤M := by
  have hdpos : 0<d := by omega
  have ht : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have ha := mul_le_mul_of_nonneg_right (alpha_le_two_thirds hd) ht
  have hr := mul_le_mul_of_nonneg_left (R_ge_log2 n) (show (0:ℝ)≤d by positivity)
  have hl := loss_nonneg hdpos n
  nlinarith

lemma log4_eq : Real.log (4:ℝ)=2*Real.log 2 := by
  rw [show (4:ℝ)=2^(2:ℕ) by norm_num,Real.log_pow]
  norm_num

lemma log12L_le_R (n:ℕ) : Real.log (12*(L n:ℝ))≤R n := by
  unfold R Z
  have h : (0:ℝ)<L n := by exact_mod_cast L_pos n
  exact Real.log_le_log (mul_pos (by norm_num) h) (mul_le_mul_of_nonneg_right
    (by norm_num : (12:ℝ)≤16) h.le)

lemma log12L_nonneg (n:ℕ) : 0≤Real.log (12*(L n:ℝ)) := by
  apply Real.log_nonneg
  have h : (1:ℝ)≤L n := by exact_mod_cast L_pos n
  linarith

lemma child_log_sum {p q:ℕ} (hp:0<p) (hq:0<q) :
    Real.log (2*(p:ℝ))/Real.log 2+Real.log (2*(q:ℝ))/Real.log 2≤
      2*Real.log ((p+q:ℕ):ℝ)/Real.log 2 := by
  have hprod : (2*(p:ℝ))*(2*(q:ℝ))≤((p+q:ℕ):ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((p:ℝ)-(q:ℝ))]
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  norm_num at hlog
  rw [←add_div]
  push_cast
  exact (div_le_div_iff_of_pos_right log2_pos).mpr (by linarith)

lemma common_loss_bound {p q n:ℕ} (hp:0<p) (hq:0<q) :
    loss p n+loss q n +
      ((p+q:ℕ):ℝ)*(alpha p+alpha q)*Real.log 2+
      alpha p*Real.log (12*(L n:ℝ))+alpha q*Real.log 4+
      Real.log 2/2 ≤ 2*loss (p+q) n-2*R n +
        (alpha p + alpha q - 1)*((p+q:ℕ):ℝ)*Real.log 2 := by
  have hdp : 0<p+q := by omega
  have hd : (2:ℝ)≤(p+q:ℕ) := by exact_mod_cast (show 2≤p+q by omega)
  have hA := alpha_bounds hp
  have hB := alpha_bounds hq
  have hR := R_nonneg n
  have h2 := log2_pos
  have hsum := mul_le_mul_of_nonneg_right (child_log_sum hp hq) hR
  unfold loss at *
  have hLog : Real.log (2*((p+q:ℕ):ℝ))=Real.log 2+Real.log ((p+q:ℕ):ℝ) :=
    Real.log_mul (by norm_num) (by exact_mod_cast hdp.ne')
  rw [hLog]
  have hdiv : (Real.log 2+Real.log ((p+q:ℕ):ℝ))/Real.log 2=
      1+Real.log ((p+q:ℕ):ℝ)/Real.log 2 := by field_simp [h2.ne']
  rw [hdiv]
  have hratio : alpha p*Real.log (12*(L n:ℝ))≤R n :=
    (mul_le_mul_of_nonneg_right hA.2 (log12L_nonneg n)).trans (by simpa using log12L_le_R n)
  have hfour : alpha q*Real.log 4≤2*Real.log 2 := by
    rw [log4_eq]
    simpa using mul_le_mul_of_nonneg_right hB.2 (show 0≤2*Real.log 2 by positivity)
  have hR2 := R_ge_log2 n
  push_cast at *
  ring_nf at hsum hratio hfour ⊢
  linarith only [hsum,hratio,hfour,hR2,hR]

-- The scalar ledger once the actual local multiplication has been established.
lemma mixed_scale {p q n:ℕ} (hp:0<p) (hpq:p≤q) (hn:0<n)
    (hlarge:64*((p+q:ℕ):ℝ)*R n<Real.log (n:ℝ))
    {M m x y:ℝ}
    (hm:Real.log (n:ℝ)-((p+q:ℕ):ℝ)*Real.log 2≤m)
    (hxy:x+y≤2*M)
    (hy:y≤2*M-Real.log (n:ℝ)/2+((p+q:ℕ):ℝ)*R n)
    (hprod:alpha p*(m-y-Real.log (12*(L n:ℝ)))+
      alpha q*(m-x-Real.log 4)-loss p n-loss q n-Real.log 2/2≤M) :
    alpha (p+q)*Real.log (n:ℝ)-loss (p+q) n≤M := by
  have hq : 0<q := hp.trans_le hpq
  let d := p+q
  let A := alpha p
  let B := alpha q
  let T := Real.log (n:ℝ)
  let s := R n
  have hA := alpha_bounds hp
  have hB := alpha_bounds hq
  have hAB : B≤A := alpha_antitone hp hpq
  have hAn : 0≤A := by change 0≤alpha p;linarith
  have hBn : 0≤B := by change 0≤alpha q;linarith
  have ht : 0≤T := Real.log_nonneg (by exact_mod_cast hn)
  have hs : 0≤s := R_nonneg n
  have hxy' := mul_le_mul_of_nonneg_left hxy hBn
  have hy' := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hAB)
  have hm' := mul_le_mul_of_nonneg_left hm (add_nonneg hAn hBn)
  let baseCost : ℝ := loss p n+loss q n+(d:ℝ)*(A+B)*Real.log 2+
      A*Real.log (12*(L n:ℝ))+B*Real.log 4+Real.log 2/2
  have hineq : (3*A+B)/2*T-baseCost-(A-B)*(d:ℝ)*s≤(1+2*A)*M := by
    change A*(m-y-Real.log (12*(L n:ℝ)))+B*(m-x-Real.log 4)-
      loss p n-loss q n-Real.log 2/2≤M at hprod
    change (A+B)*(T-(d:ℝ)*Real.log 2)≤(A+B)*m at hm'
    change _ ≤ (A-B)*(2*M-T/2+(d:ℝ)*s) at hy'
    unfold baseCost
    nlinarith
  have hbase : baseCost≤(1+2*A)*loss d n-2*s := by
    have hb : baseCost ≤ 2*loss d n-2*s+(A+B-1)*(d:ℝ)*Real.log 2 :=
      common_loss_bound hp hq
    have hl : (d:ℝ)*Real.log 2 ≤ loss d n := by
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by unfold d;omega)
      have hh := Real.log_nonneg (show 1≤2*(d:ℝ) by linarith)
      unfold loss
      exact le_add_of_nonneg_right (by have := log2_pos; have := R_nonneg n; positivity)
    have he : A+B-1≤2*A-1 := by linarith
    have h₁ := mul_le_mul_of_nonneg_right he (show 0≤(d:ℝ)*Real.log 2 by have := log2_pos; positivity)
    have h₂ := mul_le_mul_of_nonneg_left hl (show 0≤2*A-1 by unfold A;linarith)
    linarith only [hb,h₁,h₂]
  have hδ : 0≤recSlack p q := recSlack_nonneg hp hpq
  have hsave : (A-B)*(d:ℝ)*s≤recSlack p q*T+2*s := by
    by_cases hbal:q≤2*p
    · have hdle : (d:ℝ)≤3*(p:ℝ) := by exact_mod_cast (show d≤3*p by unfold d;omega)
      have hdelta : A-B≤1/(2*(p:ℝ)) := by
        unfold A B alpha
        linarith [delta_upper hp,delta_pos hq]
      have hpR : 0<(p:ℝ) := by exact_mod_cast hp
      have h₁ := mul_le_mul_of_nonneg_right hdelta (show (0:ℝ)≤d by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hdle (show 0≤1/(2*(p:ℝ)) by positivity)
      have heq : (1/(2*(p:ℝ)))*(3*(p:ℝ))=3/2 := by field_simp [hpR.ne']
      rw [heq] at h₂
      have h₃ : (A-B)*(d:ℝ)≤3/2 := by nlinarith [h₁,h₂]
      have h₄ := mul_le_mul_of_nonneg_right h₃ hs
      nlinarith [mul_nonneg hδ ht]
    · have hqbig : 2*p<q := by omega
      have hdelta : A-B≤1/(2*(p:ℝ)) := by
        unfold A B alpha
        linarith [delta_upper hp,delta_pos hq]
      have h₁ := mul_le_mul_of_nonneg_right hdelta
        (mul_nonneg (show (0:ℝ)≤d by positivity) hs)
      have h₂ := mul_le_mul_of_nonneg_left hlarge.le
        (show 0≤1/(128*(p:ℝ)) by positivity)
      have h₃ := mul_le_mul_of_nonneg_right (recSlack_unbalanced hp hqbig) ht
      change (1/(128*(p:ℝ)))*(64*(d:ℝ)*s)≤_ at h₂
      have heq : (1/(128*(p:ℝ)))*(64*(d:ℝ)*s)=
          (1/(2*(p:ℝ)))*((d:ℝ)*s) := by
        field_simp [show (p:ℝ)≠0 by positivity];ring
      rw [heq] at h₂
      nlinarith [h₁,h₂,h₃]
  have hL := loss_nonneg (show 0<d by unfold d;omega) n
  have hden : 2≤1+2*A := by change 2≤1+2*alpha p;linarith
  have hL' := mul_le_mul_of_nonneg_right hden hL
  have hSlack : recSlack p q=(3*A+B)/2-(1+2*A)*alpha d := rfl
  rw [hSlack] at hsave
  have htarget : (1+2*A)*(alpha d*T-loss d n)≤(1+2*A)*M := by
    nlinarith [hineq,hbase,hsave,hL']
  exact (mul_le_mul_iff_right₀ (by linarith : 0<1+2*A)).mp htarget

end
end Erdos539Sharp
