import HistogramBridge

open scoped BigOperators

namespace B3Histogram

private theorem sum_index_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_index_sq_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i:ℝ)^2) =
      (n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Centered integer mesh has its exact second moment. -/
theorem centered_mesh_moment (n : ℕ) :
    (∑ i ∈ Finset.range n, (((n:ℝ)-1)/2-(i:ℝ))^2) =
      ((n:ℝ)^3-(n:ℝ))/12 := by
  calc
    _ = ∑ i ∈ Finset.range n, ((((n:ℝ)-1)/2)^2 -
        ((n:ℝ)-1)*(i:ℝ)+(i:ℝ)^2) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_index_real, sum_index_sq_real]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

private theorem telescoping_diff (n : ℕ) (b : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (b (i+1)-b i)) = b n-b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem summation_by_parts_mesh (n : ℕ) (b : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (i:ℝ)*(b (i+1)-b i)) =
      (n:ℝ)*b n-∑ i ∈ Finset.range n, b (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- Discrete integration by parts: the mass of a zero-ended mesh is the
pairing of its centered index with its discrete derivative. -/
theorem centered_diff_mass (n : ℕ) (b : ℕ → ℝ)
    (h₀ : b 0 = 0) (hn : b n = 0) :
    (∑ i ∈ Finset.range n, (((n:ℝ)-1)/2-(i:ℝ))*(b (i+1)-b i)) =
      ∑ i ∈ Finset.range n, b (i+1) := by
  calc
    _ = ∑ i ∈ Finset.range n, (((n:ℝ)-1)/2*(b (i+1)-b i) -
        (i:ℝ)*(b (i+1)-b i)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, telescoping_diff,
        summation_by_parts_mesh, h₀, hn]
      ring

/-- Sharp discrete Sobolev inequality with zero endpoint knots.
No positivity assumption on the sequence is needed. -/
theorem sharp_mesh_derivative (n : ℕ) (b : ℕ → ℝ)
    (h₀ : b 0 = 0) (hn : b n = 0) :
    12*(∑ i ∈ Finset.range n, b (i+1))^2 ≤
      ((n:ℝ)^3-(n:ℝ))*(∑ i ∈ Finset.range n, (b (i+1)-b i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun i => ((n:ℝ)-1)/2-(i:ℝ)) (fun i => b (i+1)-b i)
  rw [centered_diff_mass n b h₀ hn, centered_mesh_moment] at h
  linarith only [h]

/-- Parabolic knots attain the mesh derivative bound exactly, for every
length, including degenerate meshes. -/
theorem parabolic_mesh_attains (n : ℕ) :
    let b : ℕ → ℝ := fun i => (i:ℝ)*((n:ℝ)-(i:ℝ))
    12*(∑ i ∈ Finset.range n, b (i+1))^2 =
      ((n:ℝ)^3-(n:ℝ))*(∑ i ∈ Finset.range n, (b (i+1)-b i)^2) := by
  dsimp only
  let b : ℕ → ℝ := fun i => (i:ℝ)*((n:ℝ)-(i:ℝ))
  change 12*(∑ i ∈ Finset.range n, b (i+1))^2 =
    ((n:ℝ)^3-(n:ℝ))*(∑ i ∈ Finset.range n, (b (i+1)-b i)^2)
  have hb (i : ℕ) : b (i+1)-b i = 2*(((n:ℝ)-1)/2-(i:ℝ)) := by
    simp only [b, Nat.cast_add, Nat.cast_one]
    ring
  have hmass := centered_diff_mass n b (by simp [b]) (by simp [b])
  have h₁ : (∑ i ∈ Finset.range n, (((n:ℝ)-1)/2-(i:ℝ))*(b (i+1)-b i)) =
      2*(∑ i ∈ Finset.range n, (((n:ℝ)-1)/2-(i:ℝ))^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hb]; ring)
  have h₂ : (∑ i ∈ Finset.range n, (b (i+1)-b i)^2) =
      4*(∑ i ∈ Finset.range n, (((n:ℝ)-1)/2-(i:ℝ))^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hb]; ring)
  rw [h₁, centered_mesh_moment] at hmass
  rw [h₂, centered_mesh_moment, ← hmass]
  ring

/-- Conversion from the sharp mesh derivative bound to the exact positive
denominator correction in the finite B3 estimate. -/
theorem finite_histogram_corrected_bound {c k N u E D : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hu : 0 < u)
    (hL : 1 ≤ N+u-1)
    (hlo : c*(k*u)^4 ≤ (N+u-1)*(E-D/6))
    (hderiv : 12*(k*u)^4 ≤
      (2*(N+u-1)*(4*(N+u-1)^2-1))*D)
    (hhi : E ≤ 2*k*u^4+2*k^2*(1+Real.sqrt (8*u))*u^3) :
    k^3 ≤ ((N+u-1)*(2+2*k*(1+Real.sqrt (8*u))/u))/
      (c+1/(4*(N+u-1)^2-1)) := by
  let L : ℝ := N+u-1
  have hL' : 1 ≤ L := hL
  have hpos : 0 < 4*L^2-1 := by nlinarith
  change c*(k*u)^4 ≤ L*(E-D/6) at hlo
  change 12*(k*u)^4 ≤ (2*L*(4*L^2-1))*D at hderiv
  have hD : (k*u)^4/(4*L^2-1) ≤ L*D/6 := by
    apply (div_le_iff₀ hpos).2
    linarith only [hderiv]
  apply finite_histogram_b3_bound (c := c+1/(4*L^2-1))
    (by positivity) hk hu (by linarith) _ hhi
  change (c+1/(4*L^2-1))*(k*u)^4 ≤ L*E
  calc
    _ = c*(k*u)^4 + (k*u)^4/(4*L^2-1) := by ring
    _ ≤ L*(E-D/6)+ L*D/6 := add_le_add hlo hD
    _ = _ := by ring

end B3Histogram

#print axioms B3Histogram.centered_mesh_moment
#print axioms B3Histogram.centered_diff_mass
#print axioms B3Histogram.sharp_mesh_derivative
#print axioms B3Histogram.parabolic_mesh_attains

#print axioms B3Histogram.finite_histogram_corrected_bound
