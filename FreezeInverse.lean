/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Inverse freeze relation and automatic small-h on the late branch.
-/
module
public import PhysicalTime

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Svyable.AgingSpring
open Set Filter
open scoped Topology

noncomputable def inverseFreeze (p z : ℝ) : ℝ :=
  (p/2)^(-p)*z^(1-p)*Real.exp (-(p/2)*z)

noncomputable def inverseFreezeTime (p z : ℝ) : ℝ :=
  (p/2)*z*Real.exp (z/2)

theorem inverseFreeze_pos {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    0 < inverseFreeze p z := by
  unfold inverseFreeze
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hz _)) (Real.exp_pos _)

theorem inverseFreezeTime_pos {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    0 < inverseFreezeTime p z := by unfold inverseFreezeTime; positivity

theorem inverseFreeze_product {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    inverseFreeze p z*(inverseFreezeTime p z)^p=z := by
  unfold inverseFreeze inverseFreezeTime
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity : 0 ≤ p/2) hz.le,←Real.exp_mul]
  calc
    _ = ((p/2)^(-p)*(p/2)^p)*(z^(1-p)*z^p)*
      (Real.exp (-(p/2)*z)*Real.exp (z/2*p)) := by ring
    _ = z := by
      rw [← Real.rpow_add (by positivity : 0 < p/2),← Real.rpow_add hz,
        ← Real.exp_add,show -p+p=0 by ring,show 1-p+p=1 by ring,
        show -(p/2)*z+z/2*p=0 by ring,Real.rpow_zero,Real.rpow_one,Real.exp_zero,one_mul,mul_one]

/-- Every positive freeze parameter z yields an exact physical freeze
solution at ε=inverseFreeze(p,z). -/
theorem inverseFreeze_realizes {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    let ε := inverseFreeze p z
    let t := inverseFreezeTime p z
    ε*t^p=z ∧ frequency ε p t=decayRate ε p t := by
  dsimp only
  let ε := inverseFreeze p z
  let t := inverseFreezeTime p z
  have ht : 0 < t := inverseFreezeTime_pos hp hz
  have hpz : ε*t^p=z := inverseFreeze_product hp hz
  have hpow : t^(p-1)*t=t^p := by
    rw [←Real.rpow_add_one ht.ne',sub_add_cancel]
  refine ⟨hpz,?_⟩
  change Real.exp (-ε*t^p/2)=ε*p/2*t^(p-1)
  rw [show -ε*t^p/2 = -z/2 by rw [←hpz]; ring]
  have hmul : (ε*p/2*t^(p-1))*t = p*z/2 := by
    calc
      _ = p/2*(ε*(t^(p-1)*t)) := by ring
      _ = _ := by rw [hpow,hpz]; ring
  have hfreq : Real.exp (-z/2)*t = p*z/2 := by
    unfold t inverseFreezeTime
    rw [show -z/2= -(z/2) by ring,Real.exp_neg]
    field_simp
  exact (mul_right_cancel₀ ht.ne') (hfreq.trans hmul.symm)

/-- Conversely, a positive physical freeze satisfies the exact inverse
relation, with no discarded branch. -/
theorem freeze_inverse {ε p t : ℝ} (hε : 0 < ε) (hp : 0 < p) (ht : 0 < t)
    (hf : frequency ε p t=decayRate ε p t) :
    t=inverseFreezeTime p (ε*t^p) ∧ ε=inverseFreeze p (ε*t^p) := by
  let z := ε*t^p
  have hz : 0 < z := mul_pos hε (Real.rpow_pos_of_pos ht _)
  have hpow : t^(p-1)*t=t^p := by rw [←Real.rpow_add_one ht.ne',sub_add_cancel]
  unfold frequency decayRate at hf
  rw [show -ε*t^p/2 = -z/2 by dsimp [z]; ring] at hf
  have he : Real.exp (-z/2)*t=p*z/2 := by
    rw [hf]
    calc
      _ = p/2*(ε*(t^(p-1)*t)) := by ring
      _ = _ := by rw [hpow]; dsimp [z]; ring
  have ht' : t=inverseFreezeTime p z := by
    unfold inverseFreezeTime
    rw [show -z/2= -(z/2) by ring,Real.exp_neg] at he
    apply (mul_right_cancel₀ (inv_ne_zero (Real.exp_pos (z/2)).ne'))
    calc
      _ = p*z/2 := by linarith
      _ = _ := by field_simp
  refine ⟨ht',?_⟩
  have he' := inverseFreeze_product hp hz
  rw [←ht'] at he'
  apply (mul_right_cancel₀ (Real.rpow_pos_of_pos ht p).ne')
  exact he'.symm

theorem inverseFreeze_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (inverseFreeze p) atTop (𝓝 0) := by
  unfold inverseFreeze
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1-p) (p/2) (by positivity)).const_mul ((p/2)^(-p))
  simpa only [mul_zero,mul_assoc] using h

theorem inverseFreeze_continuousOn {p : ℝ} (_hp : 0 < p) :
    ContinuousOn (inverseFreeze p) (Ioi 0) := by
  unfold inverseFreeze
  intro z hz
  have hc : ContinuousAt (fun x : ℝ => x^(1-p)) z := Real.continuousAt_rpow_const z _ (Or.inl hz.ne')
  exact ((continuousAt_const.mul hc).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt

/-- A large (late) freeze exists for every sufficiently small positive
ε, and its z-parameter exceeds any prescribed threshold Z.
This is the missing quantifier bridge to h=1/z small. -/
theorem late_freeze_exists {p Z : ℝ} (hp : 0 < p) (hZ : 0 < Z) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∃ t > 0, frequency ε p t=decayRate ε p t ∧ Z ≤ ε*t^p := by
  refine ⟨inverseFreeze p Z,inverseFreeze_pos hp hZ,?_⟩
  intro ε hε hε0
  have hevent : ∀ᶠ z : ℝ in atTop, inverseFreeze p z < ε :=
    (inverseFreeze_tendsto_zero hp).eventually (gt_mem_nhds hε)
  obtain ⟨R,hR,hRε⟩ := ((eventually_ge_atTop (Z+1)).and hevent).exists
  have hZR : Z ≤ R := by linarith
  have hcont : ContinuousOn (inverseFreeze p) (Icc Z R) :=
    (inverseFreeze_continuousOn hp).mono (fun z hz => hZ.trans_le hz.1)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hZR hcont
    (show ε∈Icc (inverseFreeze p R) (inverseFreeze p Z) from ⟨hRε.le,hε0.le⟩)
  have hz0 := hZ.trans_le hz.1
  have hreal := inverseFreeze_realizes hp hz0
  simp only at hreal
  rw [he] at hreal
  exact ⟨inverseFreezeTime p z,inverseFreezeTime_pos hp hz0,hreal.2,by rw [hreal.1]; exact hz.1⟩

/-- Uniform exclusion of bounded late-freeze parameters as ε→0.
Compactness is enough; no branch-monotonicity assumption is hidden. -/
theorem late_freeze_parameter_diverges {p L M : ℝ} (hp : 0 < p) (hL : 0 < L) :
    ∃ ε0 > 0, ∀ ε t : ℝ, 0 < ε → ε < ε0 → 0 < t →
      frequency ε p t=decayRate ε p t → L ≤ ε*t^p → M < ε*t^p := by
  by_cases hLM : L ≤ M
  · have hcont : ContinuousOn (inverseFreeze p) (Icc L M) :=
      (inverseFreeze_continuousOn hp).mono (fun z hz => hL.trans_le hz.1)
    obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc L M).Nonempty from ⟨L,⟨le_rfl,hLM⟩⟩) hcont
    refine ⟨inverseFreeze p z,inverseFreeze_pos hp (hL.trans_le hz.1),?_⟩
    intro ε t hε hε0 ht hf htL
    by_contra! htM
    have hi := (freeze_inverse hε hp ht hf).2
    have hle : inverseFreeze p z ≤ inverseFreeze p (ε*t^p) := hmin (show ε*t^p∈Icc L M from ⟨htL,htM⟩)
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro ε t hε hε0 ht hf htL
    exact (lt_of_not_ge hLM).trans_le htL

/-- When 0 < p < 1, the early inverse-freeze branch also tends to ε=0.
Thus small ε by itself cannot select the large-z branch. -/
theorem early_freeze_inverse_tendsto_zero {p : ℝ} (_hp : 0 < p) (hp1 : p < 1) :
    Tendsto (inverseFreeze p) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (inverseFreeze p) := by
    unfold inverseFreeze
    exact (continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ 1-p)).comp continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hz : inverseFreeze p 0=0 := by
    unfold inverseFreeze
    rw [Real.zero_rpow (by linarith : 1-p≠0),mul_zero,zero_mul]
  simpa only [hz] using (hcont.continuousAt (x:=0)).tendsto

#print axioms inverseFreeze_product
#print axioms inverseFreeze_realizes
#print axioms freeze_inverse
#print axioms inverseFreeze_tendsto_zero
#print axioms late_freeze_exists
#print axioms late_freeze_parameter_diverges
#print axioms early_freeze_inverse_tendsto_zero

/-- For every prescribed small-h threshold the actual late freeze
conditions are met for all sufficiently small ε. In particular this
discharges the h≤H hypothesis of physical_time_last_zero_expansion. -/
theorem late_freeze_small_h {p H : ℝ} (hp : 0 < p) (hH : 0 < H) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∃ t > 0, ∃ ℓ > 0, frequency ε p t=decayRate ε p t ∧
        ℓ*frequency ε p t=1 ∧ 1/(ε*t^p) ≤ H := by
  obtain ⟨ε0,hε0,he⟩ := late_freeze_exists hp (show 0 < 1/H by positivity)
  refine ⟨ε0,hε0,?_⟩
  intro ε hε hε'
  obtain ⟨t,ht,hf,hZ⟩ := he ε hε hε'
  have hz : 0 < ε*t^p := mul_pos hε (Real.rpow_pos_of_pos ht _)
  have hfreq : 0 < frequency ε p t := by unfold frequency; positivity
  refine ⟨t,ht,1/frequency ε p t,by positivity,hf,?_,?_⟩
  · field_simp
  · apply (div_le_iff₀ hz).mpr
    have hmul := (div_le_iff₀ hH).mp hZ
    nlinarith

#print axioms late_freeze_small_h

/-- Full original small-ε result: the late freeze and its small-h
condition are supplied by the inverse-freeze theorem rather than
assumed. -/
theorem physical_epsilon_last_zero_expansion {p : ℝ} (hp : 0 < p) :
    ∃ u0 r1 r2 : ℝ,
      terminalSolution universalQ u0=0 ∧ 0 < terminalVelocity universalQ u0 ∧
      r1 = -coefficientOne universalQ (firstPotential p) u0 / terminalVelocity universalQ u0 ∧
      r2 = -(deriv (coefficientOne universalQ (firstPotential p)) u0*r1+
           coefficientTwo universalQ (firstPotential p) (secondPotential p) u0) /
           terminalVelocity universalQ u0 ∧
      ∃ ε0 > 0, ∃ E ≥ 0,
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ t > 0, ∃ ℓ > 0, frequency ε p t=decayRate ε p t ∧
            ℓ*frequency ε p t=1 ∧
            let h := 1/(ε*t^p)
            Solves (stiffness ε p) (physicalTerminal p h t ℓ) (physicalTerminalVelocity p h t ℓ) ∧
            Tendsto (physicalTerminal p h t ℓ) atTop (𝓝 1) ∧
            Tendsto (physicalTerminalVelocity p h t ℓ) atTop (𝓝 0) ∧
            ∃ T > 0, physicalTerminal p h t ℓ T=0 ∧
              (∀ s > T, 0 < physicalTerminal p h t ℓ s) ∧
              |T-(t+ℓ*(u0+h*r1+h^2*r2))| ≤ ℓ*E*h^3 := by
  obtain ⟨u0,r1,r2,hz,hd,hr1,hr2,H,hH,_,E,hE,hExp⟩ :=
    physical_time_last_zero_expansion hp
  obtain ⟨ε0,hε0,hFreeze⟩ := late_freeze_small_h hp hH
  refine ⟨u0,r1,r2,hz,hd,hr1,hr2,ε0,hε0,E,hE,?_⟩
  intro ε hε hε'
  obtain ⟨t,ht,ℓ,hℓ,hf,hl,hh⟩ := hFreeze ε hε hε'
  exact ⟨t,ht,ℓ,hℓ,hf,hl,hExp ε t ℓ hε ht hf hl hh⟩

#print axioms physical_epsilon_last_zero_expansion

end Svyable.AgingSpring
