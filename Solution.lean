/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import Moving
public import Upper
@[expose] public section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace Orthant
noncomputable section
open scoped Classical

def positiveParts {ι : Type} (F : Finset (ι → ℝ)) : Finset (ι → ℝ) :=
  (F ×ˢ F).image fun p i => max (p.1 i - p.2 i) 0

def sharpOrder (d : ℕ) (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ F : Finset (Fin d → ℝ), F.Nonempty →
      c * (F.card : ℝ)^a ≤ ((positiveParts F).card : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
      (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
      ((positiveParts F).card : ℝ) ≤ C * (n : ℝ)^a)

def recursion (r : ℕ → ℝ) : Prop :=
  r 1 = 1 ∧ ∀ d : ℕ, 1 < d →
    IsLeast {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p + q = d ∧
      x = (r p + r q)/(1 + r p + r q)} (r d)

open Erdos539Sharp Real
open Erdos539Sharp.Frame
local instance (priority := 10000) pointR (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _
local instance (priority := 10000) pointZ (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

lemma realization {ι : Type} {d : ℕ} (e : Fin d ≃ ι) (F:Finset (ι→ℤ))
    (n:ℕ) (hn:n≤F.card) :
    ∃ T : Finset (Fin d → ℝ), T.card=n ∧ (∀ x∈T, ∀ i, ∃ z:ℤ,x i=z) ∧
      (positiveParts T).card ≤ (shadow F).card := by
  let g := fun x : ι→ℤ => fun i:Fin d => (x (e i):ℝ)
  have hg : Function.Injective g := by
    intro x y h
    funext i
    have hh := congrFun h (e.symm i)
    simpa [g] using hh
  have hn' : n ≤ (F.image g).card := by rw [Finset.card_image_of_injective _ hg];exact hn
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hn'
  refine ⟨T,hc,?_,?_⟩
  · intro x hx i
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (hT hx)
    exact ⟨y (e i),rfl⟩
  · have hsub : positiveParts T ⊆ (shadow F).image g := by
      intro w hw
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (hT hx)
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hT hy)
      refine Finset.mem_image.mpr ⟨positive u v,Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
      funext i
      simp [g,positive]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem attain (d:ℕ) (hd:0<d) : sharpOrder d (rate d) := by
  obtain ⟨c,_,hc⟩ := lower_uniform d
  obtain ⟨C,hC,_,_,hb⟩ := construct d hd
  refine ⟨exp (-c),C,exp_pos _,hC,?_,?_⟩
  · intro F hF
    have hg := hc (Fin d) (by simp)
    rw [Fintype.card_fin] at hg
    obtain ⟨x,hx,hg'⟩ := hg F hF
    have hs : plusLabels F x ⊆ positiveParts F := by
      intro u hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    have hlt := Real.exp_le_exp.mpr hg'
    unfold lp lnCard at hlt
    rw [Real.exp_log (card_pos_real (plus_nonempty hF x))] at hlt
    rw [rpow_def_of_pos (card_pos_real hF),←exp_add,show -c+log (F.card:ℝ)*rate d =
        rate d*log (F.card:ℝ)-c by ring]
    exact hlt.trans (by exact_mod_cast Finset.card_le_card hs)
  · intro n hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨ι,t,hi,F,hf,hq,_⟩ := hb (log n) (Real.log_nonneg (by exact_mod_cast hn))
    let _ : Fintype ι := t
    rw [exp_log hnr] at hf
    have e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hi).symm
    obtain ⟨T,hT,hz,hp⟩ := realization e F n (by exact_mod_cast hf)
    refine ⟨T,hT,hz,?_⟩
    rw [rpow_def_of_pos hnr,mul_comm (log _)]
    exact (show ((positiveParts T).card:ℝ) ≤ (shadow F).card by exact_mod_cast hp).trans hq

theorem law : recursion rate := by
  refine ⟨by rw [rate,dite_eq_right (by decide)],?_⟩
  intro d hd
  refine ⟨rate_split hd,?_⟩
  rintro _ ⟨p,q,hp,hq,he,rfl⟩
  exact rate_le hp hq he

lemma first_four {r : ℕ → ℝ} (h : recursion r) :
    r 2 = 2/3 ∧ r 3 = 5/8 ∧ r 4 = 4/7 := by
  have h1 := h.1
  have h2 : r 2 = 2/3 := by
    obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 2 (by decide)).1
    rw [show p=1 by omega,show q=1 by omega,h1] at he
    norm_num at he
    exact he
  have h3 : r 3 = 5/8 := by
    obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 3 (by decide)).1
    rcases (show p=1 ∧ q=2 ∨ p=2 ∧ q=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [he,h1,h2] <;> norm_num
  refine ⟨h2,h3,le_antisymm ?_ ?_⟩
  · apply (h.2 4 (by decide)).2
    exact ⟨2,2,by decide,by decide,rfl,by rw [h2];norm_num⟩
  · obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 4 (by decide)).1
    rcases (show p=1 ∧ q=3 ∨ p=2 ∧ q=2 ∨ p=3 ∧ q=1 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [he] <;> norm_num [h1,h2,h3]

theorem fixed_dimension :
    (∃ r : ℕ → ℝ, recursion r ∧ ∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      sharpOrder 3 (5/8) ∧ sharpOrder 4 (4/7) := by
  have h := first_four law
  exact ⟨⟨rate,law,attain⟩,h.2.1 ▸ attain 3 (by decide),h.2.2 ▸ attain 4 (by decide)⟩


def bend (a : ℝ) := 1 - 1/(2*a)

lemma bend_add {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    bend a + bend b ≤ 4 * bend (fuse a b) := by
  have h : 0 < a+b := by positivity
  have h' : 0 < 1+a+b := by positivity
  unfold bend fuse
  field_simp
  nlinarith [sq_nonneg (a-b)]

lemma chord (k d : ℕ) (hd : 0<d) :
    3*(2:ℝ)^k - d ≤ 4*((2:ℝ)^k)^2 * bend (rate d) := by
  induction k generalizing d with
  | zero =>
    by_cases h : d≤2
    · rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> norm_num [law.1,(first_four law).1,bend]
    have h3 : (3:ℝ) ≤ d := by exact_mod_cast (show 3≤d by omega)
    have hp : 0 < 2*rate d := by linarith [(rate_range d).1]
    have hh : 0 ≤ bend (rate d) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (by linarith [(rate_range d).1]))
    norm_num
    linarith
  | succ k ih =>
    rw [pow_succ]
    by_cases h : d=1
    · rw [h,law.1]
      have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      norm_num [bend]
      nlinarith [sq_nonneg ((2:ℝ)^k-1)]
    obtain ⟨p,q,hp,hq,rfl,he⟩ := rate_split (show 1<d by omega)
    rw [he,Nat.cast_add]
    have hb := bend_add (a:=rate p) (b:=rate q)
      (by linarith [(rate_range p).1]) (by linarith [(rate_range q).1])
    linarith only [ih p hp, ih q hq, mul_le_mul_of_nonneg_left hb (sq_nonneg ((2:ℝ)^k))]

lemma pure_bound (k : ℕ) :
    rate (2^k) ≤ (2:ℝ)^k / (2*2^k-1) := by
  induction k with
  | zero => norm_num [law.1]
  | succ k ih =>
    have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hr := (rate_range (2^k)).1
    apply (rate_le (p:=2^k) (q:=2^k) (by positivity) (by positivity)
      (by rw [pow_succ]; omega)).trans
    unfold fuse
    rw [pow_succ,div_le_div_iff₀ (by linarith) (by linarith)]
    rw [le_div_iff₀ (by linarith)] at ih
    linarith

lemma clean_end (k : ℕ) :
    8*((2:ℝ)^k)^2 * (rate (2^k) - 1/2) ≤ 2*2^k+2 := by
  have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_right (pure_bound k) (1/2))
    (by positivity : (0:ℝ) ≤ 8*(2^k)^2)).trans
  have h : (0:ℝ) < 2*2^k - 1 := by linarith
  have he : ((2:ℝ)^k / (2*2^k-1) - 1/2) * (2*2^k-1) = 1/2 := by
    rw [sub_mul,div_mul_cancel₀ _ h.ne']
    ring
  apply (mul_le_mul_iff_left₀ h).mp
  rw [mul_assoc,he]
  linarith

lemma join_upper {p q d : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q=d) :
    4*(rate d - 1/2) ≤ (rate p - 1/2)+(rate q - 1/2) := by
  have hh := rate_le hp hq hd
  have h : 0 < 1+rate p+rate q := by linarith [(rate_range p).1,(rate_range q).1]
  have hi : 4*(fuse (rate p) (rate q) - 1/2) ≤ (rate p - 1/2)+(rate q - 1/2) := by
    unfold fuse
    field_simp
    nlinarith [sq_nonneg (rate p+rate q-1)]
  linarith

lemma roof (k d : ℕ) (hl : 2^k ≤ d) (hu : d ≤ 2*2^k) :
    8*((2:ℝ)^k)^2 * (rate d - 1/2) ≤ 3*2^k-d+2*((k:ℝ)+1) := by
  induction k generalizing d with
  | zero =>
    norm_num at hl hu
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> norm_num [law.1,(first_four law).1]
  | succ k ih =>
    rw [pow_succ] at hl hu
    rw [pow_succ (2:ℝ) k,Nat.cast_succ]
    have ht : 0 < (2:ℕ)^k := by positivity
    obtain ⟨p,q,hp,hq,hd,he⟩ : ∃ p q : ℕ, 2^k ≤ p ∧ p ≤ 2*2^k ∧ p+q=d ∧
        (q=2^k ∨ q=2*2^k) := by
      by_cases h : d ≤ 3*2^k
      · exact ⟨d-2^k,2^k,by omega,by omega,by omega,Or.inl rfl⟩
      · exact ⟨d-2*2^k,2*2^k,by omega,by omega,by omega,Or.inr rfl⟩
    have hin : 8*((2:ℝ)^k)^2 * (rate q - 1/2) ≤ 3*2^k-q+2 := by
      rcases he with rfl|rfl
      · push_cast
        linarith only [clean_end k]
      · rw [mul_comm (2:ℕ) (2^k), ← pow_succ (2:ℕ) k]
        push_cast
        have hh := clean_end (k+1)
        rw [pow_succ (2:ℝ)] at hh
        rw [pow_succ (2:ℝ)]
        linarith only [hh]
    have hj := join_upper (p:=p) (q:=q) (by omega) (by omega) hd
    have hn : (p:ℝ)+q=d := by exact_mod_cast hd
    linarith only [hn,hin,ih p hp hq,mul_le_mul_of_nonneg_left hj (sq_nonneg ((2:ℝ)^k))]

lemma floor_bound (k d : ℕ) (hd : 0<d) :
    3*(2:ℝ)^k-d ≤ 8*((2:ℝ)^k)^2 * (rate d - 1/2) := by
  have hr := (rate_range d).1
  have hp : 0 < 2*rate d := by linarith
  have hb : bend (rate d) ≤ 2*(rate d-1/2) := by
    unfold bend
    field_simp
    nlinarith [sq_nonneg (2*rate d-1)]
  linarith only [chord k d hd,mul_le_mul_of_nonneg_left hb (sq_nonneg ((2:ℝ)^k))]

theorem dimension_profile :
    ∃ r : ℕ → ℝ, recursion r ∧ (∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      ∀ k d : ℕ, 2^k ≤ d → d ≤ 2*2^k →
        3*(2:ℝ)^k-d ≤ 8*((2:ℝ)^k)^2 * (r d - 1/2) ∧
        8*((2:ℝ)^k)^2 * (r d - 1/2) ≤ 3*2^k-d+2*((k:ℝ)+1) := by
  refine ⟨rate,law,attain,?_⟩
  intro k d hl hu
  exact ⟨floor_bound k d (lt_of_lt_of_le (by positivity) hl),roof k d hl hu⟩

theorem moving_dimension :
    ∃ r : ℕ → ℝ, recursion r ∧ (∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      (∀ k d : ℕ, 2^k ≤ d → d ≤ 2*2^k →
        3*(2:ℝ)^k-d ≤ 8*((2:ℝ)^k)^2 * (r d - 1/2) ∧
        8*((2:ℝ)^k)^2 * (r d - 1/2) ≤ 3*2^k-d+2*((k:ℝ)+1)) ∧
      ∀ d : ℕ, 0 < d →
        (∀ F : Finset (Fin d → ℝ), F.Nonempty →
          r d * Real.log F.card - (d*Real.log 2 +
            8*Real.log (16*((Nat.log 2 F.card + 1 : ℕ):ℝ))*Real.log (2*(d:ℝ)))
          ≤ Real.log (positiveParts F).card) ∧
        (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
          (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
          9*((positiveParts F).card:ℝ) ≤ 45^d*(n:ℝ)^(r d)) := by
  refine ⟨rate,law,attain,?_,?_⟩
  · intro k d hl hu
    exact ⟨floor_bound k d (lt_of_lt_of_le (by positivity) hl),roof k d hl hu⟩
  intro d hd
  constructor
  · intro F hF
    obtain ⟨x,hx,hg⟩ := moving_lower F.card d hd (Fin d) (Fintype.card_fin d) F hF le_rfl
    exact hg.trans (local_le_posDiff hx)
  · intro n hn
    obtain ⟨C,_,_,hc,hb⟩ := construct d hd
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨ι,t,hi,F,hf,hq,_⟩ := hb (log n) (Real.log_nonneg (by exact_mod_cast hn))
    let _ : Fintype ι := t
    rw [exp_log hnr] at hf
    have e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hi).symm
    obtain ⟨T,hT,hz,hp⟩ := realization e F n (by exact_mod_cast hf)
    refine ⟨T,hT,hz,?_⟩
    rw [rpow_def_of_pos hnr,mul_comm (log _)]
    have h₁ := (show ((positiveParts T).card:ℝ) ≤ (shadow F).card by exact_mod_cast hp).trans hq
    linarith only [h₁,mul_le_mul_of_nonneg_right hc (exp_pos (rate d*log n)).le]


lemma overhead (k:ℕ) (hk:32≤k) :
    8*(2*(k:ℝ)+18)*(k+3) ≤ 3*2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ (2:ℝ) k,Nat.cast_succ]
    have hh : (32:ℝ)≤k := by exact_mod_cast h
    nlinarith

lemma high_fee (k:ℕ) (hk:32≤k) (e:ℕ) (he:e=3*2^k) :
    fee e (2^(512*e^2)) ≤ 2*(e:ℝ)*log 2 := by
  have hx : (e:ℝ)=3*2^k := by exact_mod_cast he
  have hz : 0<(e:ℝ) := by rw [hx];positivity
  have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hb : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hpos : 0<log 2 := by linarith [half_log]
  have hv : log (2*(e:ℝ)) ≤ (k+3:ℝ)*log 2 := by
    have h : 2*(e:ℝ) ≤ (2:ℝ)^(k+3) := by rw [hx,pow_add];linarith
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hu : R (2^(512*e^2)) ≤ (2*(k:ℝ)+18)*log 2 := by
    unfold R Z L
    rw [Nat.log_pow (by decide : 1<(2:ℕ))]
    push_cast
    have h : 16*(512*(e:ℝ)^2+1) ≤ (2:ℝ)^(2*k+18) := by
      rw [hx,pow_add,mul_comm (2:ℕ) k,pow_mul]
      nlinarith [sq_nonneg ((2:ℝ)^k-1)]
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hv' : log (2*(e:ℝ)) ≤ k+3 := hv.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  have h0 : 0 ≤ log (2*(e:ℝ)) := Real.log_nonneg (by rw [hx];linarith)
  have hh := mul_le_mul hu hv' h0 (by positivity)
  unfold fee
  have he' : 8*(2*(k:ℝ)+18)*(k+3) ≤ (e:ℝ) := by rw [hx];exact overhead k hk
  linarith only [hh,mul_le_mul_of_nonneg_right he' hpos.le]

lemma pop_log (d:ℕ) :
    log ((2^(512*d^2):ℕ):ℝ) = 512*(d:ℝ)^2*log 2 := by
  rw [log_nat_pow 2 (by decide)]
  norm_num

lemma low_phase (k d:ℕ) (hk:32≤k) (hd:d=2^k) :
    ∃ F:Finset (Fin d → ℝ), F.card=2^(512*d^2) ∧
      (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
      log (positiveParts F).card ≤ (256*(d:ℝ)^2+135*d)*log 2 := by
  have hdp : 0<d := by rw [hd];positivity
  have ht : (128:ℝ) ≤ d := by
    rw [hd,Nat.cast_pow,Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨C,hC,_,hc,hb⟩ := construct d hdp
  let n : ℕ := 2^(512*d^2)
  have hn : 0<n := by unfold n; positivity
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨ι,t,hi,F,hf,hq,_⟩ := hb (log n) (Real.log_nonneg (by exact_mod_cast hn))
  let _ : Fintype ι := t
  rw [exp_log hnr] at hf
  have e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hi).symm
  obtain ⟨T,hT,hz,hp⟩ := realization e F n (by exact_mod_cast hf)
  refine ⟨T,hT,hz,?_⟩
  have h₁ := (show ((positiveParts T).card:ℝ) ≤ (shadow F).card by exact_mod_cast hp).trans hq
  have hT' : T.Nonempty := Finset.card_pos.mp (by rw [hT];exact hn)
  have hlog := Real.log_le_log (show 0<((positiveParts T).card:ℝ) from card_pos_real (pd_nonempty hT')) h₁
  rw [Real.log_mul hC.ne' (exp_pos _).ne',Real.log_exp] at hlog
  have hcl : log C ≤ (d:ℝ)*(6*log 2) := by
    have hh : C ≤ ((2:ℝ)^6)^d := by
      apply le_trans (show C ≤ (45:ℝ)^d by linarith)
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hh' := Real.log_le_log hC hh
    rw [Real.log_pow,Real.log_pow] at hh'
    push_cast at hh'
    exact hh'
  have hr : 8*(d:ℝ)^2*(rate d-1/2) ≤ 2*d+2 := by
    rw [hd,Nat.cast_pow,Nat.cast_ofNat]
    exact clean_end k
  have hs : 512*(d:ℝ)^2*(rate d-1/2) ≤ 129*d := by linarith only [hr,ht]
  unfold n at hlog
  rw [pop_log] at hlog
  linarith only [hlog,hcl,mul_le_mul_of_nonneg_right hs (by linarith [half_log] : 0≤log 2)]

lemma high_phase (k e:ℕ) (hk:32≤k) (he:e=3*2^k)
    (F:Finset (Fin e → ℝ)) (hf:F.card=2^(512*e^2)) :
    (256*(e:ℝ)^2+142*e)*log 2 ≤ log (positiveParts F).card := by
  have hep : 0<e := by rw [he];positivity
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hf];positivity)
  obtain ⟨x,hx,hh⟩ := moving_lower F.card e hep (Fin e) (Fintype.card_fin e) F hF le_rfl
  have hl := hh.trans (local_le_posDiff hx)
  unfold lnCard at hl
  rw [hf,pop_log] at hl
  have hr := floor_bound (k+1) e hep
  rw [pow_succ (2:ℝ) k] at hr
  have he' : (e:ℝ)=3*2^k := by exact_mod_cast he
  have hs : 144*(e:ℝ) ≤ 512*(e:ℝ)^2*(rate e-1/2) := by
    rw [he'] at hr ⊢
    linarith only [hr]
  change _ ≤ log ((posDiff F).card:ℝ)
  linarith only [hl,high_fee k hk e he,mul_le_mul_of_nonneg_right hs (by linarith [half_log] : 0≤log 2)]

theorem critical_oscillation :
    (∃ r : ℕ → ℝ, recursion r ∧ (∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      (∀ k d : ℕ, 2^k ≤ d → d ≤ 2*2^k →
        3*(2:ℝ)^k-d ≤ 8*((2:ℝ)^k)^2 * (r d - 1/2) ∧
        8*((2:ℝ)^k)^2 * (r d - 1/2) ≤ 3*2^k-d+2*((k:ℝ)+1)) ∧
      ∀ d : ℕ, 0 < d →
        (∀ F : Finset (Fin d → ℝ), F.Nonempty →
          r d * Real.log F.card - (d*Real.log 2 +
            8*Real.log (16*((Nat.log 2 F.card + 1 : ℕ):ℝ))*Real.log (2*(d:ℝ)))
          ≤ Real.log (positiveParts F).card) ∧
        (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
          (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
          9*((positiveParts F).card:ℝ) ≤ 45^d*(n:ℝ)^(r d))) ∧
    ∀ k d e : ℕ, 32 ≤ k → d = 2^k → e = 3*2^k →
      (∃ F : Finset (Fin d → ℝ), F.card = 2^(512*d^2) ∧
        (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
        Real.log (positiveParts F).card ≤ (256*(d:ℝ)^2+135*d)*Real.log 2) ∧
      (∀ F : Finset (Fin e → ℝ), F.card = 2^(512*e^2) →
        (256*(e:ℝ)^2+142*e)*Real.log 2 ≤ Real.log (positiveParts F).card) := by
  exact ⟨moving_dimension,fun k d e hk hd he => ⟨low_phase k d hk hd,high_phase k e hk he⟩⟩

#print axioms critical_oscillation
end
end Orthant
