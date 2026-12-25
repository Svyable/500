module

public import SwitchingConsensus

@[expose] public section

set_option maxHeartbeats 1000000
open scoped BigOperators
open Finset

namespace Svyable.SwitchingConsensus

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Cross-incidence Gram entries encode which time-local edges actually interact. -/
def cross (b : ℕ → E → V → ℝ) (t r : ℕ) (e f : E) : ℝ := ∑ i, b t e i * b r f i

theorem dot_lap_cross (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (t r : ℕ) (e : E) (x : V → ℝ) :
    (∑ i, b t e i * lap (b r) (w r) x i) =
      ∑ f, cross b t r e f * (w r f * grad (b r) x f) := by
  unfold lap cross
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact triangular transport of the initial edge field from paid edge
differences, rather than a uniform operator-norm estimate. -/
theorem frozen_gradient_feedback (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η : ℝ) (x0 : V → ℝ) (t : ℕ) (e : E) :
    grad (b t) x0 e = grad (b t) (trace b w η x0 t) e +
      η * ∑ r ∈ range t, ∑ f, cross b t r e f * (w r f * grad (b r) (trace b w η x0 r) f) := by
  have h : ∀ i, x0 i = trace b w η x0 t i +
      η * ∑ r ∈ range t, lap (b r) (w r) (trace b w η x0 r) i := by
    intro i
    have h' := trace_sub b w η x0 t i
    rw [← Finset.mul_sum] at h'
    linarith
  calc
    grad (b t) x0 e = ∑ i, b t e i * (trace b w η x0 t i +
        η * ∑ r ∈ range t, lap (b r) (w r) (trace b w η x0 r) i) := by
      unfold grad
      exact Finset.sum_congr rfl fun i _ => by rw [← h i]
    _ = grad (b t) (trace b w η x0 t) e +
        ∑ i, ∑ r ∈ range t, η * (b t e i * lap (b r) (w r) (trace b w η x0 r) i) := by
      simp only [mul_add, Finset.sum_add_distrib]
      unfold grad
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, dot_lap_cross]

/-- Squared Frobenius tariff of the strictly lower time-block Gram matrix. -/
def overlap (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ range m, ∑ e, w t e * ∑ r ∈ range t, ∑ f, w r f * (cross b t r e f)^2

theorem overlap_nonneg (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (m : ℕ) (hw : ∀ t e, t < m → 0 ≤ w t e) : 0 ≤ overlap b w m := by
  unfold overlap
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (hw t e (mem_range.mp ht))
  apply Finset.sum_nonneg
  intro r hr
  apply Finset.sum_nonneg
  intro f _
  exact mul_nonneg (hw r f ((mem_range.mp hr).trans (mem_range.mp ht))) (sq_nonneg _)

/-- Weighted Cauchy-Schwarz on a finite prefix and all its edges. -/
theorem time_edge_cs (w : ℕ → E → ℝ) (t : ℕ) (hw : ∀ r < t, ∀ f, 0 ≤ w r f)
    (u v : ℕ → E → ℝ) :
    (∑ r ∈ range t, ∑ f, w r f * u r f * v r f)^2 ≤
      (∑ r ∈ range t, ∑ f, w r f * (u r f)^2) *
      (∑ r ∈ range t, ∑ f, w r f * (v r f)^2) := by
  let I := (range t) ×ˢ (Finset.univ : Finset E)
  have h := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun p => Real.sqrt (w p.1 p.2)*u p.1 p.2)
    (fun p => Real.sqrt (w p.1 p.2)*v p.1 p.2)
  have hleft : (∑ p ∈ I, (Real.sqrt (w p.1 p.2)*u p.1 p.2) *
      (Real.sqrt (w p.1 p.2)*v p.1 p.2)) =
      ∑ p ∈ I, w p.1 p.2 * u p.1 p.2 * v p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 < t := mem_range.mp (mem_product.mp hp).1
    calc
      _ = (Real.sqrt (w p.1 p.2))^2*u p.1 p.2*v p.1 p.2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hw _ hp' _)]
  have hsq (z : ℕ → E → ℝ) : (∑ p ∈ I, (Real.sqrt (w p.1 p.2)*z p.1 p.2)^2) =
      ∑ p ∈ I, w p.1 p.2 * (z p.1 p.2)^2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [mul_pow, Real.sq_sqrt (hw _ (mem_range.mp (mem_product.mp hp).1) _)]
  rw [hleft, hsq u, hsq v] at h
  simpa only [I, Finset.sum_product] using h

/-- Geometry-sensitive aggregate comparison. No bound on the instantaneous
operator norm is used in this comparison: it charges actual edge overlap. -/
theorem frozen_overlap_bound (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η s : ℝ) (x0 : V → ℝ) (m : ℕ) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e) :
    (∑ t ∈ range m, energy (b t) (w t) x0) ≤
      ((1+s)+(1+s⁻¹)*η^2*overlap b w m) *
      (∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t)) := by
  let A := fun t => energy (b t) (w t) (trace b w η x0 t)
  let S := ∑ t ∈ range m, A t
  have hA : ∀ t < m, 0 ≤ A t := fun t ht =>
    energy_nonneg _ _ (fun e => hw t e ht) _
  let D := fun t e => ∑ r ∈ range t, ∑ f, w r f * (cross b t r e f)^2
  have hD : ∀ t < m, ∀ e, 0 ≤ D t e := by
    intro t ht e
    exact Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun f _ =>
      mul_nonneg (hw r f ((mem_range.mp hr).trans ht)) (sq_nonneg _)
  have hterm : ∀ t < m, ∀ e,
      (grad (b t) x0 e - grad (b t) (trace b w η x0 t) e)^2 ≤ η^2 * D t e * S := by
    intro t ht e
    have hp : (∑ r ∈ range t, A r) ≤ S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_subset_range.mpr ht.le
      · intro r hr _
        exact hA r (mem_range.mp hr)
    have h := time_edge_cs w t (fun r hr f => hw r f (hr.trans ht))
      (fun r f => cross b t r e f) (fun r f => grad (b r) (trace b w η x0 r) f)
    have hl : (∑ r ∈ range t, ∑ f, cross b t r e f *
          (w r f * grad (b r) (trace b w η x0 r) f)) =
        ∑ r ∈ range t, ∑ f, w r f * cross b t r e f *
          grad (b r) (trace b w η x0 r) f := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [frozen_gradient_feedback b w η x0 t e, add_sub_cancel_left, hl, mul_pow]
    have h' : (∑ r ∈ range t, ∑ f, w r f * cross b t r e f *
      grad (b r) (trace b w η x0 r) f)^2 ≤ D t e * ∑ r ∈ range t, A r := h
    calc
      _ ≤ η^2 * (D t e * ∑ r ∈ range t, A r) :=
        mul_le_mul_of_nonneg_left h' (sq_nonneg _)
      _ ≤ η^2 * (D t e * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (hD t ht e)) (sq_nonneg _)
      _ = _ := by ring
  have hk : ∀ t < m, energy (b t) (w t) (fun i => x0 i - trace b w η x0 t i) ≤
      η^2 * (∑ e, w t e * D t e) * S := by
    intro t ht
    unfold energy
    rw [mul_comm (η^2), Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    have hsub : grad (b t) (fun i => x0 i - trace b w η x0 t i) e =
          grad (b t) x0 e - grad (b t) (trace b w η x0 t) e := by
      simp [grad, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    calc
      _ ≤ w t e * (η^2*D t e*S) := mul_le_mul_of_nonneg_left (hterm t ht e) (hw t e ht)
      _ = _ := by ring
  have hi : 0 ≤ 1+s⁻¹ := by positivity
  calc
    _ ≤ ∑ t ∈ range m, ((1+s)*A t +
        (1+s⁻¹)*(η^2*(∑ e, w t e * D t e)*S)) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      exact (frozen_energy_le (b t) (w t) (fun e => hw t e ht') x0 _ s hs).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hk t ht') hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have he : (∑ t ∈ range m, (1+s⁻¹)*(η^2*(∑ e, w t e*D t e)*S)) =
          (1+s⁻¹)*η^2*S*overlap b w m := by
        rw [overlap, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by
          change (1+s⁻¹)*(η^2*(∑ e, w t e*D t e)*S) =
            (1+s⁻¹)*η^2*S*(∑ e, w t e*D t e)
          ring
      rw [he]
      change (1+s)*S + (1+s⁻¹)*η^2*S*overlap b w m = _
      ring

/-- A second valid tariff, suitable for adaptive min selection against the
uniform spectral tariff. Only the one-step loss cap is used here. -/
theorem switching_overlap_contraction (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η M s gap : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hη : 0 ≤ η) (hstep : η*M ≤ 1) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hl : ∀ t < m, ∀ x, sqNorm (lap (b t) (w t) x) ≤ M * energy (b t) (w t) x)
    (hzero : ∑ i, x0 i = 0)
    (hgap : ∀ x : V → ℝ, (∑ i, x i) = 0 → gap*sqNorm x ≤ ∑ t ∈ range m, energy (b t) (w t) x) :
    η*(2-η*M)*gap*sqNorm x0 ≤
      ((1+s)+(1+s⁻¹)*η^2*overlap b w m) *
      (sqNorm x0-sqNorm (trace b w η x0 m)) := by
  have h := (hgap x0 hzero).trans (frozen_overlap_bound b w η s x0 m hs hw)
  have ha : 0 ≤ η*(2-η*M) := mul_nonneg hη (by linarith)
  have ho := overlap_nonneg b w m hw
  have hc : 0 ≤ (1+s)+(1+s⁻¹)*η^2*overlap b w m := by positivity
  calc
    _ = (η*(2-η*M))*(gap*sqNorm x0) := by ring
    _ ≤ (η*(2-η*M))*(((1+s)+(1+s⁻¹)*η^2*overlap b w m) *
          (∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t))) :=
      mul_le_mul_of_nonneg_left h ha
    _ = ((1+s)+(1+s⁻¹)*η^2*overlap b w m) *
          (η*(2-η*M)*(∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (block_loss b w η M x0 m hl) hc

/-- Both tariffs are valid on each instance, so taking their minimum is valid.
The common cost must not be selected from an uncertified estimate. -/
theorem switching_adaptive_contraction (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η M s gap : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hstep : η*M ≤ 1) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hn : ∀ t < m, ∀ x, energy (b t) (w t) x ≤ M * sqNorm x)
    (hl : ∀ t < m, ∀ x, sqNorm (lap (b t) (w t) x) ≤ M * energy (b t) (w t) x)
    (hzero : ∑ i, x0 i = 0)
    (hgap : ∀ x : V → ℝ, (∑ i, x i) = 0 → gap*sqNorm x ≤ ∑ t ∈ range m, energy (b t) (w t) x) :
    η*(2-η*M)*gap*sqNorm x0 ≤
      min ((1+s)+(1+s⁻¹)*η^2*M^2*triangular m)
          ((1+s)+(1+s⁻¹)*η^2*overlap b w m) *
      (sqNorm x0-sqNorm (trace b w η x0 m)) := by
  rcases le_total ((1+s)+(1+s⁻¹)*η^2*M^2*triangular m)
      ((1+s)+(1+s⁻¹)*η^2*overlap b w m) with h | h
  · rw [min_eq_left h]
    exact switching_block_contraction b w η M s gap x0 m hM hη hstep hs hw hn hl hzero hgap
  · rw [min_eq_right h]
    exact switching_overlap_contraction b w η M s gap x0 m hη hstep hs hw hl hzero hgap

#print axioms switching_adaptive_contraction

#print axioms dot_lap_cross
#print axioms frozen_gradient_feedback
#print axioms overlap_nonneg
#print axioms time_edge_cs
#print axioms frozen_overlap_bound
#print axioms switching_overlap_contraction

end Svyable.SwitchingConsensus
