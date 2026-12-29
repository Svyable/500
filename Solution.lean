/- Copyright 2026 Sven Hardy Benson. AI-assisted. Apache-2.0.
Threshold definitions from Formal Conjectures (Apache-2.0). -/
module
public import Tensor
@[expose] public section
namespace Erdos539
noncomputable section
open Real Filter
open scoped Topology Finset
set_option maxHeartbeats 3000000

def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, A.card = n →
  m ≤ ((A ×ˢ A).image fun (a,b) ↦ a / a.gcd b).card

noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

def residual (n:ℕ) : ℝ := (log (cofactorThreshold n)-log n/2)/√(log n)

def scale (f:ℕ→ℕ) (n:ℕ) := log (f n)/log n
def err (f g:ℕ→ℕ) (n:ℕ) :=
  12500000000002/√(log (n:ℝ)) + (76478/100000:ℝ)*
    √(scale g n-scale f n+25000000000004/log n)

lemma err_zero (f g:ℕ→ℕ) (hf:Tendsto (scale f) atTop (𝓝 1))
    (hg:Tendsto (scale g) atTop (𝓝 1)) : Tendsto (err f g) atTop (𝓝 0) := by
  have ht : Tendsto (fun n:ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_sqrt_atTop.comp ht
  have h₁ := (tendsto_const_nhds (x:=(12500000000002:ℝ))).div_atTop hu
  have h₂ := (tendsto_const_nhds (x:=(25000000000004:ℝ))).div_atTop ht
  have h := h₁.add ((((hg.sub hf).add h₂).sqrt).const_mul (76478/100000:ℝ))
  unfold err
  simpa [Function.comp_def] using! h

lemma between (f g:ℕ→ℕ) (n:ℕ) (hn:1<n) (hf:1<f n) (hfg:f n≤g n) :
    residual (g n)*√(scale g n) ≤ residual (f n)*√(scale f n)+err f g n := by
  have hp : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have ha : 0<log (f n:ℝ) := Real.log_pos (by exact_mod_cast hf)
  have hb : 0<log (g n:ℝ) := Real.log_pos (by exact_mod_cast hf.trans_le hfg)
  have ht : log (cofactorThreshold (g n))-log (g n)/2 ≤
      log (cofactorThreshold (f n))-log (f n)/2+12500000000002+
      (76478/100000:ℝ)*√(log (g n)-log (f n)+25000000000004) :=
    Erdos539Upper.transfer (by omega : 0<f n) hfg
  have hm := Real.log_le_log (show 0<(f n:ℝ) by exact_mod_cast (by omega : 0<f n))
    (show (f n:ℝ) ≤ g n by exact_mod_cast hfg)
  unfold residual err scale
  rw [←sub_div,←add_div,Real.sqrt_div (by linarith : 0≤log (g n:ℝ)-log (f n:ℝ)+25000000000004),
    Real.sqrt_div ha.le,Real.sqrt_div hb.le]
  have hs : 0<√(log (n:ℝ)) := by positivity
  have hsa : 0<√(log (f n:ℝ)) := by positivity
  have hsb : 0<√(log (g n:ℝ)) := by positivity
  rw [←mul_div_assoc,div_mul_cancel₀ _ hsb.ne',←mul_div_assoc,div_mul_cancel₀ _ hsa.ne',
    ←mul_div_assoc,←add_div,←add_div]
  apply (div_le_div_iff_of_pos_right hs).mpr
  linarith only [ht]

theorem sampling :
    (∀ m n : ℕ, 0<n → n≤m →
      log (cofactorThreshold m) - log m/2 ≤ log (cofactorThreshold n) - log n/2 +
        12500000000002 + (76478/100000:ℝ)*√(log m-log n+25000000000004)) ∧
    ∀ (a b:ℕ→ℕ) (c:ℝ), Tendsto a atTop atTop → Tendsto b atTop atTop →
      (∀ᶠ n in atTop, a n ≤ n ∧ n ≤ b n) →
      Tendsto (fun n => log (a n)/log n) atTop (𝓝 1) →
      Tendsto (fun n => log (b n)/log n) atTop (𝓝 1) →
      (Tendsto residual atTop (𝓝 c) ↔
       Tendsto (fun n => residual (a n)) atTop (𝓝 c) ∧
       Tendsto (fun n => residual (b n)) atTop (𝓝 c)) := by
  refine ⟨fun _ _ hn hm => Erdos539Upper.transfer hn hm,?_⟩
  intro a b c ha hb hab h₁ h₂
  refine ⟨fun h => ⟨h.comp ha,h.comp hb⟩,?_⟩
  rintro ⟨hx,hy⟩
  have hi : Tendsto (scale id) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    exact (div_self (Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)).ne').symm
  have hl : Tendsto (fun n => residual (b n)*√(scale b n)-err id b n) atTop (𝓝 c) := by
    simpa [scale] using! (hy.mul h₂.sqrt).sub (err_zero id b hi h₂)
  have hu : Tendsto (fun n => residual (a n)*√(scale a n)+err a id n) atTop (𝓝 c) := by
    simpa [scale] using! (hx.mul h₁.sqrt).add (err_zero a id h₁ hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hab,eventually_gt_atTop (1:ℕ)] with n hn ht
    have hs : scale id n=1 := div_self (Real.log_pos (by exact_mod_cast ht : (1:ℝ)<n)).ne'
    have h := between id b n ht ht hn.2
    rw [hs,Real.sqrt_one,mul_one] at h
    exact sub_le_iff_le_add.mpr h
  · filter_upwards [hab,eventually_gt_atTop (1:ℕ),ha.eventually (eventually_gt_atTop 1)] with n hn ht ha'
    have hs : scale id n=1 := div_self (Real.log_pos (by exact_mod_cast ht : (1:ℝ)<n)).ne'
    have h := between a id n ht ha' hn.1
    rw [hs,Real.sqrt_one,mul_one] at h
    exact h

#print axioms sampling
end
end Erdos539
