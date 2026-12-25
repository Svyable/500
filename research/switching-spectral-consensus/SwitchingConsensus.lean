module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset

namespace Svyable.SwitchingConsensus

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Squared disagreement energy on the zero-mean subspace. -/
def sqNorm (x : V → ℝ) : ℝ := ∑ i, x i ^ 2

/-- An incidence family, with its inner product against a state. -/
def grad (b : E → V → ℝ) (x : V → ℝ) (e : E) : ℝ := ∑ i, b e i * x i

/-- Edge-weighted quadratic form; each edge is counted once. -/
def energy (b : E → V → ℝ) (w : E → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e, w e * grad b x e ^ 2

/-- The actual weighted incidence Laplacian Bᵀ W B. -/
def lap (b : E → V → ℝ) (w : E → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ e, b e i * (w e * grad b x e)

def step (b : E → V → ℝ) (w : E → ℝ) (η : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => x i - η * lap b w x i

theorem sqNorm_nonneg (x : V → ℝ) : 0 ≤ sqNorm x := by
  unfold sqNorm
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (b : E → V → ℝ) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (x : V → ℝ) : 0 ≤ energy b w x := by
  unfold energy
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

/-- Laplacian quadratic form is exactly the weighted edge energy. -/
theorem dot_lap (b : E → V → ℝ) (w : E → ℝ) (x : V → ℝ) :
    ∑ i, x i * lap b w x i = energy b w x := by
  unfold lap energy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [show (∑ i, x i * (b e i * (w e * grad b x e))) =
      ∑ i, (b e i * x i) * (w e * grad b x e) from
    Finset.sum_congr rfl (fun i _ => by ring)]
  rw [← Finset.sum_mul, ← grad]
  ring

/-- Actual update conserves the mean whenever every incidence row sums to zero. -/
theorem sum_lap_zero (b : E → V → ℝ) (w : E → ℝ) (x : V → ℝ)
    (hb : ∀ e, (∑ i, b e i) = 0) : ∑ i, lap b w x i = 0 := by
  unfold lap
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.sum_mul, hb e, zero_mul]

theorem step_sum (b : E → V → ℝ) (w : E → ℝ) (η : ℝ) (x : V → ℝ)
    (hb : ∀ e, (∑ i, b e i) = 0) :
    ∑ i, step b w η x i = ∑ i, x i := by
  simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lap_zero b w x hb, mul_zero, sub_zero]

/-- No assumption of contraction: expansion of the actual update. -/
theorem sqNorm_step (b : E → V → ℝ) (w : E → ℝ) (η : ℝ) (x : V → ℝ) :
    sqNorm (step b w η x) = sqNorm x - 2 * η * energy b w x + η^2 * sqNorm (lap b w x) := by
  unfold sqNorm step
  rw [show (∑ i, (x i - η * lap b w x i)^2) =
    ∑ i, (x i^2 - 2*η*(x i * lap b w x i) + η^2*(lap b w x i)^2) from
    Finset.sum_congr rfl (fun i _ => by ring)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dot_lap]

theorem loss_step (b : E → V → ℝ) (w : E → ℝ) (η M : ℝ) (x : V → ℝ)
    (hcap : sqNorm (lap b w x) ≤ M * energy b w x) :
    η * (2 - η * M) * energy b w x ≤ sqNorm x - sqNorm (step b w η x) := by
  rw [sqNorm_step]
  have h := mul_le_mul_of_nonneg_left hcap (sq_nonneg η)
  linarith

/-- Time-wise model, allowing disconnected graphs and arbitrary switching. -/
def trace (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ) (η : ℝ) (x0 : V → ℝ) :
    ℕ → V → ℝ
  | 0 => x0
  | t+1 => step (b t) (w t) η (trace b w η x0 t)

theorem trace_sum (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ) (η : ℝ) (x0 : V → ℝ)
    (hb : ∀ t e, (∑ i, b t e i) = 0) (t : ℕ) :
    ∑ i, trace b w η x0 t i = ∑ i, x0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (∑ i, step (b t) (w t) η (trace b w η x0 t) i) = _
    rw [step_sum _ _ _ _ (hb t), ih]

/-- Prefix telescoping identity for the actual trajectory. -/
theorem trace_sub (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ) (η : ℝ)
    (x0 : V → ℝ) (t : ℕ) (i : V) :
    trace b w η x0 t i - x0 i =
    ∑ r ∈ range t, -η * lap (b r) (w r) (trace b w η x0 r) i := by
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (trace b w η x0 t i - η * lap (b t) (w t) (trace b w η x0 t) i) - x0 i =
      trace b w η x0 t i - x0 i + -η * lap (b t) (w t) (trace b w η x0 t) i
    ring

/-- Path displacement controlled by the sum of actual, not frozen, edge energies. -/
theorem displacement (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ) (η M : ℝ)
    (x0 : V → ℝ) (t : ℕ)
    (hcap : ∀ r < t, sqNorm (lap (b r) (w r) (trace b w η x0 r)) ≤
      M * energy (b r) (w r) (trace b w η x0 r)) :
    sqNorm (fun i => trace b w η x0 t i - x0 i) ≤
      (t : ℝ) * η^2 * M * ∑ r ∈ range t, energy (b r) (w r) (trace b w η x0 r) := by
  unfold sqNorm
  simp only [trace_sub]
  calc
    (∑ i, (∑ r ∈ range t, -η * lap (b r) (w r) (trace b w η x0 r) i)^2)
        ≤ ∑ i, (t : ℝ) * ∑ r ∈ range t, (-η * lap (b r) (w r) (trace b w η x0 r) i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (range t) (fun _ => (1:ℝ))
        (fun r => -η * lap (b r) (w r) (trace b w η x0 r) i)
    _ = ∑ i, ∑ r ∈ range t, ((t : ℝ) * η^2) * (lap (b r) (w r) (trace b w η x0 r) i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = (t : ℝ) * η^2 * ∑ r ∈ range t, sqNorm (lap (b r) (w r) (trace b w η x0 r)) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sqNorm]
    _ ≤ _ := by
      have h : (∑ r ∈ range t, sqNorm (lap (b r) (w r) (trace b w η x0 r))) ≤
          M * ∑ r ∈ range t, energy (b r) (w r) (trace b w η x0 r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r hr => hcap r (Finset.mem_range.mp hr)
      calc
        _ ≤ (t : ℝ) * η^2 * (M * ∑ r ∈ range t, energy (b r) (w r) (trace b w η x0 r)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

/-- A continuous tariff parameter interpolates the two quadratic charges. -/
theorem frozen_energy_le (b : E → V → ℝ) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (x y : V → ℝ) (s : ℝ) (hs : 0 < s) :
    energy b w x ≤ (1+s) * energy b w y +
      (1+s⁻¹) * energy b w (fun i => x i - y i) := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hg : grad b x e = grad b y e + grad b (fun i => x i - y i) e := by
    unfold grad
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hg]
  have h0 : 0 ≤ (s * grad b y e - grad b (fun i => x i - y i) e)^2 := sq_nonneg _
  have h1 : (grad b y e + grad b (fun i => x i-y i) e)^2 ≤
      (1+s)*grad b y e^2 + (1+s⁻¹)*grad b (fun i => x i-y i) e^2 := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have hi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      s * (grad b y e + grad b (fun i => x i-y i) e)^2 ≤
          s * ((1+s)*grad b y e^2) + (s+1)*grad b (fun i => x i-y i) e^2 := by nlinarith
      _ = s * ((1+s)*grad b y e^2 + (1+s⁻¹)*grad b (fun i => x i-y i) e^2) := by
        rw [mul_add, show s * ((1+s⁻¹)*grad b (fun i => x i-y i) e^2) =
          (s+s*s⁻¹)*grad b (fun i => x i-y i) e^2 by ring, hi]
  calc
    _ ≤ w e * ((1+s)*grad b y e^2 + (1+s⁻¹)*grad b (fun i => x i-y i) e^2) :=
      mul_le_mul_of_nonneg_left h1 (hw e)
    _ = _ := by ring

theorem sqNorm_neg (x : V → ℝ) : sqNorm (fun i => -x i) = sqNorm x := by
  simp [sqNorm]

theorem sqNorm_sub_swap (x y : V → ℝ) :
    sqNorm (fun i => x i - y i) = sqNorm (fun i => y i - x i) := by
  unfold sqNorm
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Triangular prefix count. -/
def triangular (m : ℕ) : ℝ := ∑ t ∈ range m, (t : ℝ)

theorem triangular_eq (m : ℕ) : 2 * triangular m = (m:ℝ) * ((m:ℝ)-1) := by
  induction m with
  | zero => simp [triangular]
  | succ m ih =>
    rw [triangular, Finset.sum_range_succ, ← triangular, Nat.cast_succ]
    linarith

/-- Global ledger comparison: the aggregate graph's energy at the initial state
is bounded by paid dynamic energy, with every time prefix charged once. -/
theorem frozen_block_bound (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η M s : ℝ) (x0 : V → ℝ) (m : ℕ) (hM : 0 ≤ M) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hn : ∀ t < m, ∀ x, energy (b t) (w t) x ≤ M * sqNorm x)
    (hl : ∀ t < m, ∀ x, sqNorm (lap (b t) (w t) x) ≤ M * energy (b t) (w t) x) :
    (∑ t ∈ range m, energy (b t) (w t) x0) ≤
      ((1+s) + (1+s⁻¹)*η^2*M^2*triangular m) *
      (∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t)) := by
  let A := fun t => energy (b t) (w t) (trace b w η x0 t)
  have hA : ∀ t < m, 0 ≤ A t := fun t ht =>
    energy_nonneg _ _ (fun e => hw t e ht) _
  let S := ∑ t ∈ range m, A t
  have hterm : ∀ t < m, energy (b t) (w t) x0 ≤
      (1+s)*A t + ((1+s⁻¹)*η^2*M^2*S)*(t:ℝ) := by
    intro t ht
    have hp : (∑ r ∈ range t, A r) ≤ S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_subset_range.mpr ht.le
      · intro r hr _
        exact hA r (Finset.mem_range.mp hr)
    have hdisp := displacement b w η M x0 t (fun r hr => hl r (hr.trans ht) _)
    have hd : sqNorm (fun i => x0 i - trace b w η x0 t i) ≤ (t:ℝ)*η^2*M*S := by
      rw [sqNorm_sub_swap]
      exact hdisp.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hi : 0 ≤ 1+s⁻¹ := by positivity
    have hq := (hn t ht _).trans (mul_le_mul_of_nonneg_left hd hM)
    calc
      _ ≤ (1+s)*A t + (1+s⁻¹)*energy (b t) (w t) (fun i => x0 i - trace b w η x0 t i) :=
        frozen_energy_le _ _ (fun e => hw t e ht) _ _ s hs
      _ ≤ (1+s)*A t + (1+s⁻¹)*(M*((t:ℝ)*η^2*M*S)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hq hi)
      _ = _ := by ring
  calc
    _ ≤ ∑ t ∈ range m, ((1+s)*A t + ((1+s⁻¹)*η^2*M^2*S)*(t:ℝ)) :=
      Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp ht)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (1+s)*S + ((1+s⁻¹)*η^2*M^2*S)*triangular m = _
      ring

/-- Cumulative squared loss, obtained by telescoping the one-step expansion. -/
theorem block_loss (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η M : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hl : ∀ t < m, ∀ x, sqNorm (lap (b t) (w t) x) ≤ M * energy (b t) (w t) x) :
    η*(2-η*M)*(∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t)) ≤
      sqNorm x0 - sqNorm (trace b w η x0 m) := by
  induction m with
  | zero => simp [trace]
  | succ m ih =>
    have h₁ := ih (fun t ht => hl t (Nat.lt_succ_of_lt ht))
    have h₂ := loss_step (b m) (w m) η M (trace b w η x0 m) (hl m (Nat.lt_succ_self m) _)
    rw [Finset.sum_range_succ]
    change _ ≤ sqNorm x0 - sqNorm (step (b m) (w m) η (trace b w η x0 m))
    linarith

/-- Switching spectral contraction. No positive instantaneous gap is assumed:
only the aggregate Rayleigh inequality at mean zero and spectral upper caps.
The output is cross-multiplied so no hidden denominator positivity is needed. -/
theorem switching_block_contraction (b : ℕ → E → V → ℝ) (w : ℕ → E → ℝ)
    (η M s gap : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hstep : η*M ≤ 1) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hn : ∀ t < m, ∀ x, energy (b t) (w t) x ≤ M * sqNorm x)
    (hl : ∀ t < m, ∀ x, sqNorm (lap (b t) (w t) x) ≤ M * energy (b t) (w t) x)
    (hzero : ∑ i, x0 i = 0)
    (hgap : ∀ x : V → ℝ, (∑ i, x i) = 0 → gap*sqNorm x ≤ ∑ t ∈ range m, energy (b t) (w t) x) :
    η*(2-η*M)*gap*sqNorm x0 ≤
      ((1+s)+(1+s⁻¹)*η^2*M^2*triangular m) *
      (sqNorm x0-sqNorm (trace b w η x0 m)) := by
  have h := (hgap x0 hzero).trans (frozen_block_bound b w η M s x0 m hM hs hw hn hl)
  have ha : 0 ≤ η*(2-η*M) := mul_nonneg hη (by linarith)
  have hc : 0 ≤ (1+s)+(1+s⁻¹)*η^2*M^2*triangular m := by
    unfold triangular
    positivity
  calc
    _ = (η*(2-η*M))*(gap*sqNorm x0) := by ring
    _ ≤ (η*(2-η*M))*(((1+s)+(1+s⁻¹)*η^2*M^2*triangular m) *
          (∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t))) :=
      mul_le_mul_of_nonneg_left h ha
    _ = ((1+s)+(1+s⁻¹)*η^2*M^2*triangular m) *
          (η*(2-η*M)*(∑ t ∈ range m, energy (b t) (w t) (trace b w η x0 t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (block_loss b w η M x0 m hl) hc

/-- Ordinary undirected edge incidence, no choice of orientation affects energy. -/
def edgeInc [DecidableEq V] (a b : V) (i : V) : ℝ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

theorem edgeInc_sum [DecidableEq V] (a b : V) : ∑ i, edgeInc a b i = 0 := by
  simp [edgeInc, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem grad_edgeInc [DecidableEq V] (a b : E → V) (x : V → ℝ) (e : E) :
    grad (fun f => edgeInc (a f) (b f)) x e = x (a e) - x (b e) := by
  simp [grad, edgeInc, sub_mul, Finset.sum_sub_distrib]

theorem graph_energy [DecidableEq V] (a b : E → V) (w : E → ℝ) (x : V → ℝ) :
    energy (fun f => edgeInc (a f) (b f)) w x = ∑ e, w e * (x (a e) - x (b e))^2 := by
  simp [energy, grad_edgeInc]

/-- An explicit static cap requiring only the weighted incidence row norms.
This discharges both caps of the dynamical theorem without a spectral library. -/
def weightCap (b : E → V → ℝ) (w : E → ℝ) : ℝ :=
  ∑ e, w e * sqNorm (b e)

theorem energy_le_weightCap (b : E → V → ℝ) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (x : V → ℝ) :
    energy b w x ≤ weightCap b w * sqNorm x := by
  unfold energy weightCap
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  have h : grad b x e ^ 2 ≤ sqNorm (b e) * sqNorm x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b e) x
  calc
    _ ≤ w e * (sqNorm (b e) * sqNorm x) := mul_le_mul_of_nonneg_left h (hw e)
    _ = _ := by ring

theorem lap_le_weightCap (b : E → V → ℝ) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (x : V → ℝ) :
    sqNorm (lap b w x) ≤ weightCap b w * energy b w x := by
  have hr : ∀ e, (Real.sqrt (w e))^2 = w e := fun e => Real.sq_sqrt (hw e)
  unfold sqNorm weightCap
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i : V, (∑ e, w e * (b e i)^2) * energy b w x := by
      apply Finset.sum_le_sum
      intro i _
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
        (fun e => Real.sqrt (w e) * b e i) (fun e => Real.sqrt (w e) * grad b x e)
      have hleft : (∑ e, (Real.sqrt (w e) * b e i) *
            (Real.sqrt (w e) * grad b x e)) = lap b w x i := by
        unfold lap
        apply Finset.sum_congr rfl
        intro e _
        calc
          _ = (Real.sqrt (w e))^2 * (b e i * grad b x e) := by ring
          _ = _ := by rw [hr]; ring
      rw [hleft] at hc
      simpa only [mul_pow, hr, energy] using hc
    _ = _ := by
      simp only [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sqNorm]

/-- Ordinary graph edges have row norm at most two; loops contribute zero. -/
theorem edgeInc_norm_le [DecidableEq V] (a b : V) : sqNorm (edgeInc a b) ≤ 2 := by
  by_cases h : a = b
  · subst b
    simp [sqNorm,edgeInc]
  · unfold sqNorm
    have hs : ∀ i : V, edgeInc a b i ^ 2 =
        (if i=a then (1:ℝ) else 0) + (if i=b then 1 else 0) := by
      intro i
      by_cases ha : i=a <;> by_cases hb : i=b <;> simp_all [edgeInc]
    simp [hs,Finset.sum_add_distrib] <;> norm_num

theorem graph_weightCap_le [DecidableEq V] (a b : E → V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    weightCap (fun e => edgeInc (a e) (b e)) w ≤ 2 * ∑ e, w e := by
  unfold weightCap
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  calc
    _ ≤ w e * 2 := mul_le_mul_of_nonneg_left (edgeInc_norm_le (a e) (b e)) (hw e)
    _ = _ := by ring

/-- Graph-only client: the upper cap is discharged by total edge weight. -/
theorem graph_switching_contraction [DecidableEq V] (a b : ℕ → E → V)
    (w : ℕ → E → ℝ) (η M s gap : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hstep : η*M ≤ 1) (hs : 0 < s)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hweight : ∀ t < m, 2 * ∑ e, w t e ≤ M)
    (hzero : ∑ i, x0 i = 0)
    (hgap : ∀ x : V → ℝ, (∑ i, x i) = 0 →
      gap*sqNorm x ≤ ∑ t ∈ range m, ∑ e, w t e * (x (a t e)-x (b t e))^2) :
    η*(2-η*M)*gap*sqNorm x0 ≤
      ((1+s)+(1+s⁻¹)*η^2*M^2*triangular m) *
      (sqNorm x0-sqNorm (trace (fun t e => edgeInc (a t e) (b t e)) w η x0 m)) := by
  let B := fun t e => edgeInc (a t e) (b t e)
  have hC : ∀ t < m, weightCap (B t) (w t) ≤ M := fun t ht =>
    (graph_weightCap_le (a t) (b t) (w t) (fun e => hw t e ht)).trans (hweight t ht)
  apply switching_block_contraction B w η M s gap x0 m hM hη hstep hs hw
  · intro t ht x
    exact (energy_le_weightCap (B t) (w t) (fun e => hw t e ht) x).trans
      (mul_le_mul_of_nonneg_right (hC t ht) (sqNorm_nonneg x))
  · intro t ht x
    exact (lap_le_weightCap (B t) (w t) (fun e => hw t e ht) x).trans
      (mul_le_mul_of_nonneg_right (hC t ht) (energy_nonneg _ _ (fun e => hw t e ht) x))
  · exact hzero
  · intro x hx
    simpa only [B, graph_energy] using hgap x hx

/-- The optimal continuous tariff gives the squared Minkowski-style constant. -/
theorem optimal_tariff (η M B : ℝ) (hη : 0 < η) (hM : 0 < M) (hB : 0 < B) :
    let s := η*M*Real.sqrt B
    0 < s ∧ (1+s)+(1+s⁻¹)*η^2*M^2*B = (1+η*M*Real.sqrt B)^2 := by
  dsimp
  let v := η*M*Real.sqrt B
  have hv : 0 < v := mul_pos (mul_pos hη hM) (Real.sqrt_pos.2 hB)
  have hv2 : η^2*M^2*B = v^2 := by
    unfold v
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le]
    ring
  refine ⟨hv, ?_⟩
  change (1+v)+(1+v⁻¹)*η^2*M^2*B = (1+v)^2
  have h0 : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
  rw [show (1+v⁻¹)*η^2*M^2*B = (1+v⁻¹)*(η^2*M^2*B) by ring, hv2]
  calc
    _ = 1+v+v^2+(v⁻¹*v)*v := by ring
    _ = _ := by rw [h0]; ring

/-- Two or more steps, positive gain and cap: optimized contraction with the
explicit constant from the triangular prefix ledger. -/
theorem graph_switching_optimized [DecidableEq V] (a b : ℕ → E → V)
    (w : ℕ → E → ℝ) (η M gap : ℝ) (x0 : V → ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hM : 0 < M) (hη : 0 < η) (hstep : η*M ≤ 1)
    (hw : ∀ t e, t < m → 0 ≤ w t e)
    (hweight : ∀ t < m, 2 * ∑ e, w t e ≤ M)
    (hzero : ∑ i, x0 i = 0)
    (hgap : ∀ x : V → ℝ, (∑ i, x i) = 0 →
      gap*sqNorm x ≤ ∑ t ∈ range m, ∑ e, w t e * (x (a t e)-x (b t e))^2) :
    η*(2-η*M)*gap*sqNorm x0 ≤
      (1+η*M*Real.sqrt (triangular m))^2 *
      (sqNorm x0-sqNorm (trace (fun t e => edgeInc (a t e) (b t e)) w η x0 m)) := by
  have hB : 0 < triangular m := by
    have h := triangular_eq m
    have hn : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  obtain ⟨hs, heq⟩ := optimal_tariff η M (triangular m) hη hM hB
  have h := graph_switching_contraction a b w η M (η*M*Real.sqrt (triangular m)) gap x0 m
    hM.le hη.le hstep hs hw hweight hzero hgap
  rwa [heq] at h

#print axioms optimal_tariff
#print axioms graph_switching_optimized

#print axioms energy_le_weightCap
#print axioms lap_le_weightCap
#print axioms edgeInc_norm_le
#print axioms graph_weightCap_le
#print axioms graph_switching_contraction

#print axioms dot_lap
#print axioms step_sum
#print axioms sqNorm_step
#print axioms loss_step
#print axioms trace_sum
#print axioms displacement
#print axioms frozen_energy_le
#print axioms triangular_eq
#print axioms frozen_block_bound
#print axioms block_loss
#print axioms switching_block_contraction
#print axioms graph_energy
#print axioms edgeInc_sum

end Svyable.SwitchingConsensus
