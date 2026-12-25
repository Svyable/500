/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the Apache-2.0 license as described in LICENSE.
-/
module
public import Aggregate

@[expose] public section
open scoped BigOperators

namespace Svyable.RobustProfile

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- One simplex extreme assigns the entire slack to a single probe. -/
def residualVertex (ε : ℝ) (e : D) (d : D) : ℝ :=
  ε - if d = e then ((Fintype.card D : ℝ) + 1) * ε else 0

theorem residualVertex_feasible {ε : ℝ} (hε : 0 ≤ ε) (e : D) :
    (∀ d, residualVertex ε e d ≤ ε) ∧
      ∑ d, residualVertex ε e d = -ε := by
  constructor
  · intro d
    unfold residualVertex
    split
    · have h : 0 ≤ ((Fintype.card D : ℝ) + 1) * ε := by positivity
      linarith
    · linarith
  · simp only [residualVertex, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

theorem residualVertex_row (R : D → ℝ) (ε : ℝ) (e : D) :
    (∑ d, R d * residualVertex ε e d) =
      ε * (∑ d, R d) - R e * ((Fintype.card D : ℝ) + 1) * ε := by
  unfold residualVertex
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul]
  ring

/-- Both ends of the abstract residual simplex interval are attained.
The hypotheses say that the chosen coefficient extrema include zero. -/
theorem simplex_tariff_attained (R : D → ℝ) {ε lo hi : ℝ}
    (hε : 0 ≤ ε)
    (hlo : lo = 0 ∨ ∃ e, R e = lo)
    (hhi : hi = 0 ∨ ∃ e, R e = hi) :
    (∃ x : D → ℝ, (∀ d, x d ≤ ε) ∧ (-ε ≤ ∑ d, x d) ∧
      (∑ d, R d * x d) = ε * (∑ d, R d) - hi * ((Fintype.card D : ℝ) + 1) * ε) ∧
    (∃ x : D → ℝ, (∀ d, x d ≤ ε) ∧ (-ε ≤ ∑ d, x d) ∧
      (∑ d, R d * x d) = ε * (∑ d, R d) - lo * ((Fintype.card D : ℝ) + 1) * ε) := by
  have aux (v : ℝ) (hv : v = 0 ∨ ∃ e, R e = v) :
      ∃ x : D → ℝ, (∀ d, x d ≤ ε) ∧ (-ε ≤ ∑ d, x d) ∧
        (∑ d, R d * x d) =
          ε * (∑ d, R d) - v * ((Fintype.card D : ℝ) + 1) * ε := by
    rcases hv with rfl | ⟨e, he⟩
    · refine ⟨fun _ => ε, fun _ => le_rfl, ?_, ?_⟩
      · have hn : 0 ≤ ∑ _ : D, ε := Finset.sum_nonneg fun _ _ => hε
        linarith
      · simp only [zero_mul, sub_zero, ← Finset.sum_mul]
        ring
    · obtain ⟨h1, h2⟩ := residualVertex_feasible hε e
      refine ⟨residualVertex ε e, h1, by rw [h2], ?_⟩
      rw [residualVertex_row, he]
  exact ⟨aux hi hhi, aux lo hlo⟩

/-- Actual nonnegative integer coordinate probe. -/
def basisProbe (d : D) : D → ℕ := fun k => if k = d then 1 else 0

theorem countScore_basisProbe (a : D → ℝ) (d : D) :
    countScore a (basisProbe d) = a d := by
  classical
  change (∑ k, ((if k = d then 1 else 0 : ℕ) : ℝ) * a k) = a d
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A genuine count-panel example, not merely a box of uncorrelated
errors. The true envelope consists of a single zero profile. Candidate
row j spends all residual slack on its j-th coordinate, while the other
rows cover that coordinate at +ε. Every row fits the full aggregate query
at −ε. Thus the worst coordinate error Dε cannot be improved for all
admissible candidate lists even with a rank-complete basis. -/
theorem no_cap_coordinate_sharp [Nonempty D] (hother : ∀ d : D, ∃ j : D, j ≠ d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ d, Fits (fun _ : D → ℕ => 0) (fun j => countScore (residualVertex ε j)) ε
      (basisProbe d)) ∧
    Fits (fun _ : D → ℕ => 0) (fun j => countScore (residualVertex ε j)) ε
      (fun _ => 1) ∧
    ∀ j : D, |residualVertex ε j j| = (Fintype.card D : ℝ) * ε := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d
    constructor
    · intro j
      rw [countScore_basisProbe]
      simpa using (residualVertex_feasible hε j).1 d
    · obtain ⟨j, hj⟩ := hother d
      refine ⟨j, ?_⟩
      rw [countScore_basisProbe]
      simp only [residualVertex, ite_eq_right (Ne.symm hj), sub_zero]
      linarith
  · have hscore (j : D) : countScore (residualVertex ε j) (fun _ => 1) = -ε := by
      change (∑ d, ((1 : ℕ) : ℝ) * residualVertex ε j d) = -ε
      simp only [Nat.cast_one, one_mul]
      exact (residualVertex_feasible hε j).2
    constructor
    · intro j
      rw [hscore]
      linarith
    · let j : D := Classical.choice inferInstance
      exact ⟨j, by rw [hscore]; simp⟩
  · intro j
    have h : residualVertex ε j j = -(Fintype.card D : ℝ) * ε := by
      simp only [residualVertex, ite_eq_left rfl]
      ring
    rw [h, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card D : ℝ)),
      abs_of_nonneg hε]

/-- At the strict-gap boundary the observed max envelope of two exposed
profiles is compatible with one candidate. This is the sharp matching
separation threshold, not a claim of rank-conditioned coefficient
sharpness. -/
def pairEnvelope (q : ℕ × ℕ) : ℝ := max (-3 * (q.1 : ℝ)) (-3 * (q.2 : ℝ))

def pairCandidate : (ℕ × ℕ) →+ ℝ where
  toFun q := -(q.1 : ℝ) - (q.2 : ℝ)
  map_zero' := by simp
  map_add' := by
    intro a b
    change -((a.1 + b.1 : ℕ) : ℝ) - ((a.2 + b.2 : ℕ) : ℝ) =
      (-(a.1 : ℝ) - (a.2 : ℝ)) + (-(b.1 : ℝ) - (b.2 : ℝ))
    simp only [Nat.cast_add]
    ring

theorem margin_three_sharp :
    Fits pairEnvelope (fun _ : Unit => pairCandidate) 1 (1,0) ∧
    Fits pairEnvelope (fun _ : Unit => pairCandidate) 1 (0,1) ∧
    Fits pairEnvelope (fun _ : Unit => pairCandidate) 1 (1,1) ∧
    pairEnvelope (1,0) + pairEnvelope (0,1) = pairEnvelope (1,1) + 3 ∧
    ¬ ∃ f : Bool → Unit, Function.Injective f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro j
      norm_num [pairEnvelope, pairCandidate]
    · exact ⟨(), by norm_num [pairEnvelope, pairCandidate]⟩
  · constructor
    · intro j
      norm_num [pairEnvelope, pairCandidate]
    · exact ⟨(), by norm_num [pairEnvelope, pairCandidate]⟩
  · constructor
    · intro j
      norm_num [pairEnvelope, pairCandidate]
    · exact ⟨(), by norm_num [pairEnvelope, pairCandidate]⟩
  · norm_num [pairEnvelope]
  · rintro ⟨f, hf⟩
    exact Bool.false_ne_true (hf (Subsingleton.elim (f false) (f true)))

#print axioms margin_three_sharp
#print axioms residualVertex_feasible
#print axioms residualVertex_row
#print axioms simplex_tariff_attained
#print axioms countScore_basisProbe
#print axioms no_cap_coordinate_sharp

end Svyable.RobustProfile
