/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.

Higher-order freeze-out: exact normalization and mechanical invariants.
Krisner–Troy (DCDS 2025.102) and Long Paper I (Hexagon 2612.07724)
are prior work on escape, first-order Bessel correction, and connection.
This file makes no novelty claim for these identities.
-/
module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open Filter Set
open scoped Topology

noncomputable def stiffness (ε p t : ℝ) : ℝ :=
  Real.exp (-ε * t ^ p)

noncomputable def frequency (ε p t : ℝ) : ℝ :=
  Real.exp (-ε * t ^ p / 2)

noncomputable def decayRate (ε p t : ℝ) : ℝ :=
  ε * p / 2 * t ^ (p - 1)

noncomputable def normalizedStiffness (p z u : ℝ) : ℝ :=
  Real.exp (-z * ((1 + 2 * u / (p * z)) ^ p - 1))

theorem stiffness_pos (ε p t : ℝ) : 0 < stiffness ε p t :=
  Real.exp_pos _

/-- The actual freeze rule, not an ad hoc rescaling: if frequency equals
the log-frequency decay rate and ell is its reciprocal, the two scale
identities follow simultaneously. The selected late root is not supplied
by this theorem. -/
theorem freeze_scale (ε p t ℓ : ℝ) (hε : 0 < ε) (hp : 0 < p) (ht : 0 < t)
    (hf : frequency ε p t = decayRate ε p t)
    (hl : ℓ * frequency ε p t = 1) :
    ℓ ^ 2 * stiffness ε p t = 1 ∧
      ℓ / t = 2 / (p * (ε * t ^ p)) := by
  have hrp : t ^ (p - 1) * t = t ^ p := by
    calc
      t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (p - 1 + 1) := (Real.rpow_add ht _ _).symm
      _ = t ^ p := by rw [sub_add_cancel]
  have hz : 0 < p * (ε * t ^ p) := mul_pos hp (mul_pos hε (Real.rpow_pos_of_pos ht _))
  have he : stiffness ε p t = (frequency ε p t) ^ 2 := by
    unfold stiffness frequency
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [he, ← mul_pow, hl, one_pow]
  · have hl' : ℓ * (ε * p / 2 * t ^ (p - 1)) = 1 := by
      simpa only [hf, decayRate] using hl
    have hmul : ℓ * (p * (ε * t ^ p)) = 2 * t := by
      calc
        ℓ * (p * (ε * t ^ p)) = 2 * t * (ℓ * (ε * p / 2 * t ^ (p - 1))) := by
          rw [← hrp]
          ring
        _ = 2 * t := by rw [hl', mul_one]
    exact (div_eq_div_iff (ne_of_gt ht) (ne_of_gt hz)).mpr hmul

/-- Exact rescaled coefficient, on the physical nonnegative time domain. -/
theorem normalize_stiffness (ε p t ℓ z u : ℝ)
    (ht : 0 < t) (hz : z = ε * t ^ p)
    (hscale : ℓ / t = 2 / (p * z))
    (hnorm : ℓ ^ 2 * stiffness ε p t = 1)
    (hbase : 0 ≤ 1 + 2 * u / (p * z)) :
    ℓ ^ 2 * stiffness ε p (t + ℓ * u) = normalizedStiffness p z u := by
  have hratio : ℓ = (2 / (p * z)) * t :=
    (div_eq_iff (ne_of_gt ht)).mp hscale
  have harg : t + ℓ * u = t * (1 + 2 * u / (p * z)) := by
    conv_lhs => rw [hratio]
    ring
  have hn : ℓ ^ 2 * Real.exp (-z) = 1 := by
    unfold stiffness at hnorm
    have hneg : -z = -ε * t ^ p := by rw [hz]; ring
    rw [hneg]
    exact hnorm
  have hex : -ε * (t ^ p * (1 + 2 * u / (p * z)) ^ p) =
      -z + (-z * ((1 + 2 * u / (p * z)) ^ p - 1)) := by
    rw [hz]
    ring
  unfold stiffness normalizedStiffness
  rw [harg, Real.mul_rpow ht.le hbase, hex, Real.exp_add, ← mul_assoc, hn, one_mul]

theorem normalized_at_freeze (p z : ℝ) : normalizedStiffness p z 0 = 1 := by
  simp [normalizedStiffness]

/-- The exponential aging case is exactly the universal transition profile
for every admissible z, with no asymptotic approximation. -/
theorem normalized_p_one (z u : ℝ) (hz : z ≠ 0) :
    normalizedStiffness 1 z u = Real.exp (-2 * u) := by
  unfold normalizedStiffness
  rw [Real.rpow_one, one_mul]
  congr 1
  field_simp; ring

/-- Positive-time derivative. No artificial differentiability at the
initial cusp t=0 is assumed when 0<p<1. -/
theorem stiffness_hasDerivAt (ε p t : ℝ) (ht : 0 < t) :
    HasDerivAt (stiffness ε p)
      (-ε * p * t ^ (p - 1) * stiffness ε p t) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt ht))).const_mul (-ε)
  have he := hd.exp
  convert he using 1 <;> (try rfl); unfold stiffness; ring

theorem stiffness_deriv_nonpos (ε p t : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p) (ht : 0 < t) :
    deriv (stiffness ε p) t ≤ 0 := by
  rw [(stiffness_hasDerivAt ε p t ht).deriv]
  have h1 : 0 ≤ ε * p * t ^ (p - 1) :=
    mul_nonneg (mul_nonneg hε hp) (Real.rpow_nonneg ht.le _)
  have h2 := (stiffness_pos ε p t).le
  nlinarith [mul_nonneg h1 h2]

/-- A first-order state, with x'=v and v'=-q*x on positive times. -/
def Solves (q x v : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → HasDerivAt x (v t) t ∧ HasDerivAt v (-q t * x t) t

noncomputable def energy (q x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((v t) ^ 2 + q t * (x t) ^ 2) / 2

theorem energy_hasDerivAt {q x v : ℝ → ℝ} {t qd : ℝ}
    (hq : HasDerivAt q qd t) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-q t * x t) t) :
    HasDerivAt (energy q x v) (qd * (x t) ^ 2 / 2) t := by
  convert (((hv.pow 2).add (hq.mul (hx.pow 2))).div_const 2) using 1 <;>
    (try rfl); simp only [Pi.pow_apply]; ring

theorem aging_energy_antitone (ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
    {x v : ℝ → ℝ} (hs : Solves (stiffness ε p) x v) :
    AntitoneOn (energy (stiffness ε p) x v) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (energy (stiffness ε p) x v)
        (deriv (stiffness ε p) t * (x t) ^ 2 / 2) t := by
    exact energy_hasDerivAt
      ((stiffness_hasDerivAt ε p t ht).deriv.symm ▸ stiffness_hasDerivAt ε p t ht)
      (hs t ht).1 (hs t ht).2
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hd t ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (stiffness_deriv_nonpos ε p t hε hp ht)
        (sq_nonneg _)) (by norm_num)

noncomputable def wronskian (b w x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  b t * v t - w t * x t

/-- Exact bilinear cancellation in the shared-potential ODE. -/
theorem wronskian_hasDerivAt {q b w x v : ℝ → ℝ} {t : ℝ}
    (hb : HasDerivAt b (w t) t) (hw : HasDerivAt w (-q t * b t) t)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-q t * x t) t) :
    HasDerivAt (wronskian b w x v) 0 t := by
  convert (hb.mul hv).sub (hw.mul hx) using 1 <;>
    (try rfl); ring

theorem wronskian_constant {q b w x v : ℝ → ℝ}
    (hb : Solves q b w) (hx : Solves q x v) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    wronskian b w x v s = wronskian b w x v t := by
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt (wronskian b w x v) 0 r :=
    wronskian_hasDerivAt (hb r hr).1 (hb r hr).2 (hx r hr).1 (hx r hr).2
  have hcon : ContinuousOn (wronskian b w x v) (Ioi 0) := by
    intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (wronskian b w x v) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    intro r hr
    exact (hd r hr).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (wronskian b w x v) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) hcon hdiff (by
      rw [interior_Ioi]
      intro r hr
      rw [(hd r hr).deriv])
  have hanti : AntitoneOn (wronskian b w x v) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi _) hcon hdiff (by
      rw [interior_Ioi]
      intro r hr
      rw [(hd r hr).deriv])
  rcases le_total s t with h | h
  · exact le_antisymm (hmono hs ht h) (hanti hs ht h)
  · exact le_antisymm (hanti ht hs h) (hmono ht hs h)

/-- Terminal velocity identity, under explicit asymptotic hypotheses:
b→1, v→B and w*x→0. These are the hypotheses supplied by the weighted
tail analysis; they are not silently assumed to hold for arbitrary q. -/
theorem terminal_velocity {q b w x v : ℝ → ℝ} {B t : ℝ}
    (hb : Solves q b w) (hx : Solves q x v) (ht : 0 < t)
    (hbLim : Tendsto b atTop (𝓝 1)) (hvLim : Tendsto v atTop (𝓝 B))
    (hcross : Tendsto (fun s => w s * x s) atTop (𝓝 0)) :
    wronskian b w x v t = B := by
  have hlim : Tendsto (wronskian b w x v) atTop (𝓝 B) := by
    change Tendsto (fun s => b s * v s - w s * x s) atTop (𝓝 B)
    simpa using (hbLim.mul hvLim).sub hcross
  have he : (fun _ : ℝ => wronskian b w x v t) =ᶠ[atTop] wronskian b w x v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact wronskian_constant hb hx ht hs
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) hlim

/-- Exact pointwise transport of the terminal velocity into the sign and
size of a zero-crossing, without solving the full forward trajectory. -/
theorem crossing_velocity {q b w x v : ℝ → ℝ} {B t : ℝ}
    (hb : Solves q b w) (hx : Solves q x v) (ht : 0 < t)
    (hbLim : Tendsto b atTop (𝓝 1)) (hvLim : Tendsto v atTop (𝓝 B))
    (hcross : Tendsto (fun s => w s * x s) atTop (𝓝 0))
    (hz : x t = 0) :
    B = b t * v t := by
  have h := terminal_velocity hb hx ht hbLim hvLim hcross
  simpa [wronskian, hz] using h.symm

/-- Energy divided by stiffness has the complementary exact derivative
(Leander's December 25 aging-spring analysis). This is on q(t)≠0 and
uses the same positive-time state derivative hypotheses. -/
theorem energy_quotient_derivative {q x v : ℝ → ℝ} {t qd : ℝ}
    (hq : HasDerivAt q qd t) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-q t * x t) t) (hne : q t ≠ 0) :
    HasDerivAt (fun s => energy q x v s / q s)
      (-qd * (v t)^2 / (2 * (q t)^2)) t := by
  convert (energy_hasDerivAt hq hx hv).div hq hne using 1
  unfold energy
  field_simp
  ring

/-- Wronskian response identity for a varied coefficient, at a genuine
pointwise solution of the inhomogeneous variational ODE. -/
theorem forced_wronskian_derivative {q a b w x v : ℝ → ℝ} {t : ℝ}
    (hb : HasDerivAt b (w t) t) (hw : HasDerivAt w (-q t * b t) t)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-q t * x t - a t * b t) t) :
    HasDerivAt (wronskian b w x v) (-a t * (b t)^2) t := by
  convert (hb.mul hv).sub (hw.mul hx) using 1 <;> (try rfl); ring

/-- Where the bounded branch is nonzero, its quotient transports the
constant Wronskian directly into the crossing sign. -/
theorem quotient_derivative {b w x v : ℝ → ℝ} {t : ℝ}
    (hb : HasDerivAt b (w t) t) (hx : HasDerivAt x (v t) t) (hne : b t ≠ 0) :
    HasDerivAt (fun s => x s / b s)
      (wronskian b w x v t / (b t)^2) t := by
  convert hx.div hb hne using 1
  unfold wronskian
  ring

#print axioms freeze_scale
#print axioms normalize_stiffness
#print axioms normalized_p_one
#print axioms stiffness_hasDerivAt
#print axioms energy_hasDerivAt
#print axioms aging_energy_antitone
#print axioms wronskian_constant
#print axioms terminal_velocity
#print axioms crossing_velocity
#print axioms energy_quotient_derivative
#print axioms forced_wronskian_derivative
#print axioms quotient_derivative

end Svyable.AgingSpring
