module

public import Physlib.ClassicalMechanics.HarmonicOscillator.VaryingStiffness

@[expose] public section
open Real InnerProductSpace Time ClassicalMechanics

-- The actual exponential stiffness law of the aging spring, not a constant-stiffness proxy.
example (e : ℝ) (he : 0 ≤ e) (x : Time → EuclideanSpace ℝ (Fin 1))
    (hx : ContDiff ℝ 2 x)
    (hEOM : ∀ t, ∂ₜ (∂ₜ x) t + Real.exp (-e * t.val) • x t = 0) :
    Antitone (fun s : ℝ => HarmonicOscillator.varyingEnergy 1
      (fun t => Real.exp (-e * t.val)) x ⟨s⟩) := by
  apply HarmonicOscillator.varyingEnergy_antitone 1 _ x hx
  · fun_prop
  · intro t
    simpa using hEOM t
  · intro t
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-e * s))
        (-e * Real.exp (-e * t.val)) t.val := by
      convert ((hasDerivAt_id t.val).const_mul (-e)).exp using 1 <;> simp [mul_comm]
    have h := Time.deriv_eq_of_hasDerivAt
      (f := fun t => Real.exp (-e * t.val)) (t := t) hd
    rw [h]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (Real.exp_pos _).le

#print axioms ClassicalMechanics.HarmonicOscillator.varyingEnergy_const
#print axioms ClassicalMechanics.HarmonicOscillator.varyingEnergy_hasDerivAt
#print axioms ClassicalMechanics.HarmonicOscillator.varyingEnergy_antitone
