import MomentTomography

/-!
# Recovering binary nine-by-nine images with exact quadratic line reports

Only 729 tails of a one-dimensional switch need inspection. Its first three
entries are forced by the moments. Any two positions among 0, 2, 3 determine
a line within its report fibre. The sum at 0 and 2 varies by at most one.
-/

namespace MomentTomography

private def trits : List Int := [-1, 0, 1]

private def axisTest (p q r s t u : Int) : Prop :=
  let x := -(p + 3*q + 6*r + 10*s + 15*t + 21*u)
  let y := 3*p + 8*q + 15*r + 24*s + 35*t + 48*u
  let z := -(3*p + 6*q + 10*r + 15*s + 21*t + 28*u)
  (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ y ∧ y ≤ 1) → (-1 ≤ z ∧ z ≤ 1) →
    (-1 ≤ x+z ∧ x+z ≤ 1) ∧
    ((x = 0 ∧ z = 0) ∨ (x = 0 ∧ p = 0) ∨ (z = 0 ∧ p = 0) →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0)

private instance (p q r s t u : Int) : Decidable (axisTest p q r s t u) := by
  unfold axisTest
  infer_instance

set_option maxHeartbeats 800000 in
private theorem axisTable :
    ∀ p ∈ trits, ∀ q ∈ trits, ∀ r ∈ trits, ∀ s ∈ trits, ∀ t ∈ trits, ∀ u ∈ trits,
      axisTest p q r s t u := by
  decide +kernel

private theorem axis9 (v : Fin 9 → ℤ) (ht : Ternary v) (hz : ZeroMoments v) :
    (-1 ≤ v 0 + v 2 ∧ v 0 + v 2 ≤ 1) ∧
    ((v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 3 = 0) ∨ (v 2 = 0 ∧ v 3 = 0) → v = 0) := by
  have mem (i : Fin 9) : v i ∈ trits := by
    have hi := ht i
    simp only [trits, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := axisTable _ (mem 3) _ (mem 4) _ (mem 5) _ (mem 6) _ (mem 7) _ (mem 8)
  rcases hz with ⟨h0,h1,h2⟩
  norm_num [moment, Fin.sum_univ_succ] at h0 h1 h2
  have hx : -(v 3 + 3*v 4 + 6*v 5 + 10*v 6 + 15*v 7 + 21*v 8) = v 0 := by omega
  have hy : 3*v 3 + 8*v 4 + 15*v 5 + 24*v 6 + 35*v 7 + 48*v 8 = v 1 := by omega
  have hz' : -(3*v 3 + 6*v 4 + 10*v 5 + 15*v 6 + 21*v 7 + 28*v 8) = v 2 := by omega
  simp only [axisTest, hx, hy, hz'] at h
  obtain ⟨width, vanish⟩ := h (ht 0) (ht 1) (ht 2)
  refine ⟨width, fun he => ?_⟩
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := vanish he
  funext i
  fin_cases i <;> assumption

/-- Two selected entries in a ternary null vector never sum to ±2. -/
theorem axis_width9 (v : Fin 9 → ℤ) (ht : Ternary v) (hz : ZeroMoments v) :
    -1 ≤ v 0 + v 2 ∧ v 0 + v 2 ≤ 1 :=
  (axis9 v ht hz).1

/-- Every nonzero switch changes at least two of the three marked positions. -/
theorem axis_pair9 (v : Fin 9 → ℤ) (ht : Ternary v) (hz : ZeroMoments v)
    (h : (v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 3 = 0) ∨ (v 2 = 0 ∧ v 3 = 0)) : v = 0 :=
  (axis9 v ht hz).2 h

/-- The four fixed probes form the Cartesian square of one determining pair. -/
theorem four_fixed {P Q : Grid 9 9} (h : SameReports P Q)
    (h00 : P 0 0 = Q 0 0) (h02 : P 0 2 = Q 0 2)
    (h20 : P 2 0 = Q 2 0) (h22 : P 2 2 = Q 2 2) : P = Q := by
  have row (i : Fin 9) (e : P i 0 = Q i 0) (f : P i 2 = Q i 2) : diff P Q i = 0 :=
    axis_pair9 _ (diff_ternary P Q i) (h.1 i)
      (.inl ⟨(diff_cell_zero _ _ _ _).2 e, (diff_cell_zero _ _ _ _).2 f⟩)
  apply (diff_zero_iff P Q).1
  funext i j
  exact congrFun (axis_pair9 _ (fun k => diff_ternary P Q k j) (h.2 j)
    (.inl ⟨congrFun (row 0 h00 h02) j, congrFun (row 2 h20 h22) j⟩)) i

#print axioms axis_width9
#print axioms axis_pair9
#print axioms four_fixed

end MomentTomography
