/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the Apache-2.0 license as described in LICENSE.
-/
module
public import RobustProfile

@[expose] public section
open scoped BigOperators

namespace Svyable.RobustProfile

variable {Q I J D : Type*} [AddCommMonoid Q] [Fintype D]

/-- Aggregate all probes on one exposed face. The strict anchor can
be any included probe. -/
theorem aggregate_face {A : I → Q →+ ℝ} {H : Q → ℝ}
    (he : Envelope A H) (v : I → D → Q)
    (ha : ∀ i d, A i (v i d) = H (v i d)) (i : I) :
    H (∑ d, v i d) = ∑ d, H (v i d) := by
  classical
  obtain ⟨j, hj⟩ := (he (∑ d, v i d)).2
  have hlow := (he (∑ d, v i d)).1 i
  rw [map_sum] at hj hlow
  simp only [ha i] at hlow
  refine le_antisymm ?_ hlow
  rw [← hj]
  exact Finset.sum_le_sum fun d _ => (he (v i d)).1 j

theorem aggregate_anchor_margin {A : I → Q →+ ℝ} {H : Q → ℝ}
    (he : Envelope A H) (v : I → D → Q)
    (ha : ∀ i d, A i (v i d) = H (v i d)) {γ : ℝ}
    (hm : ∀ i j, i ≠ j → ∃ d, A j (v i d) + γ ≤ H (v i d)) :
    ∀ i j, i ≠ j → A j (∑ d, v i d) + γ ≤ H (∑ d, v i d) := by
  classical
  intro i j hij
  obtain ⟨d, hd⟩ := hm i j hij
  have hn : ∀ e : D, 0 ≤ H (v i e) - A j (v i e) :=
    fun e => sub_nonneg.mpr ((he (v i e)).1 j)
  have hs : H (v i d) - A j (v i d) ≤ ∑ e, (H (v i e) - A j (v i e)) :=
    Finset.single_le_sum (fun e _ => hn e) (Finset.mem_univ d)
  rw [Finset.sum_sub_distrib] at hs
  rw [map_sum, aggregate_face he v ha i]
  linarith

/-- Larger aggregate queries remove the candidate-count cap. A witness
is simultaneously near every probe, with its errors coupled by one sum. -/
theorem aggregate_match {H : Q → ℝ} (B : J → Q →+ ℝ) (v : I → D → Q)
    {ε : ℝ}
    (hv : ∀ i d, Fits H B ε (v i d))
    (ht : ∀ i, Fits H B ε (∑ d, v i d))
    (hp : ∀ i j, i ≠ j → Fits H B ε ((∑ d, v i d) + ∑ d, v j d))
    (hgap : ∀ i j, i ≠ j →
      H ((∑ d, v i d) + ∑ d, v j d) + 3 * ε <
        H (∑ d, v i d) + H (∑ d, v j d))
    (hface : ∀ i, H (∑ d, v i d) = ∑ d, H (v i d)) :
    ∃ f : I → J, Function.Injective f ∧
      (∀ i d, B (f i) (v i d) - H (v i d) ≤ ε) ∧
      ∀ i, -ε ≤ ∑ d, (B (f i) (v i d) - H (v i d)) := by
  classical
  choose f hf using fun i => (ht i).2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have h1 := hf i
    have h2 := hf j
    rw [← hij] at h2
    have h3 := (hp i j hne).1 (f i)
    rw [map_add] at h3
    have h4 := hgap i j hne
    linarith
  · intro i d
    have h := (hv i d).1 (f i)
    linarith
  · intro i
    have h := hf i
    rw [map_sum, hface i] at h
    rw [Finset.sum_sub_distrib]
    linarith

/-- Exact interval tariff for the coupled residual simplex. The extremal
signed coefficient, not the sum of absolute values, prices its slack. -/
theorem simplex_tariff (R x : D → ℝ) {ε lo hi : ℝ}
    (_hε : 0 ≤ ε) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hRlo : ∀ d, lo ≤ R d) (hRhi : ∀ d, R d ≤ hi)
    (hx : ∀ d, x d ≤ ε) (hs : -ε ≤ ∑ d, x d) :
    ε * (∑ d, R d) - hi * ((Fintype.card D : ℝ) + 1) * ε ≤ ∑ d, R d * x d ∧
    (∑ d, R d * x d) ≤ ε * (∑ d, R d) - lo * ((Fintype.card D : ℝ) + 1) * ε := by
  classical
  let y : D → ℝ := fun d => ε - x d
  have hy : ∀ d, 0 ≤ y d := fun d => sub_nonneg.mpr (hx d)
  have hbudget : (∑ d, y d) ≤ ((Fintype.card D : ℝ) + 1) * ε := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hL : lo * (∑ d, y d) ≤ ∑ d, R d * y d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hRlo d) (hy d)
  have hU : (∑ d, R d * y d) ≤ hi * (∑ d, y d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hRhi d) (hy d)
  have hL' := mul_le_mul_of_nonpos_left hbudget hlo
  have hU' := mul_le_mul_of_nonneg_left hbudget hhi
  have hid : (∑ d, R d * x d) =
      ε * (∑ d, R d) - ∑ d, R d * y d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [y]
    ring
  rw [hid]
  constructor <;> linarith

/-- Full count-lattice consumer: at most twice the aggregate probe cost,
with no restriction on spare candidates. Only the exposed true profiles
are recovered, injectively. -/
theorem aggregate_count_identification {L : Type*} [Fintype L] [DecidableEq L]
    (A : I → L → ℝ) (B : J → L → ℝ) (H : (L → ℕ) → ℝ)
    (v : I → D → L → ℕ) (R : I → L → D → ℝ)
    (lo hi : I → L → ℝ) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 3 * ε < γ)
    (he : Envelope (fun i => countScore (A i)) H)
    (ha : ∀ i d, countScore (A i) (v i d) = H (v i d))
    (hm : ∀ i j, i ≠ j → ∃ d, countScore (A j) (v i d) + γ ≤ H (v i d))
    (hv : ∀ i d, Fits H (fun j => countScore (B j)) ε (v i d))
    (ht : ∀ i, Fits H (fun j => countScore (B j)) ε (∑ d, v i d))
    (hp : ∀ i j, i ≠ j → Fits H (fun j => countScore (B j)) ε
      ((∑ d, v i d) + ∑ d, v j d))
    (hinv : ∀ i k l, ∑ d, R i k d * (v i d l : ℝ) = if l = k then 1 else 0)
    (hlo : ∀ i k, lo i k ≤ 0) (hhi : ∀ i k, 0 ≤ hi i k)
    (hRlo : ∀ i k d, lo i k ≤ R i k d) (hRhi : ∀ i k d, R i k d ≤ hi i k) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i k,
      ε * (∑ d, R i k d) - hi i k * ((Fintype.card D : ℝ) + 1) * ε ≤
        B (f i) k - A i k ∧
      B (f i) k - A i k ≤
        ε * (∑ d, R i k d) - lo i k * ((Fintype.card D : ℝ) + 1) * ε := by
  have hg := anchor_gap he (fun i => ∑ d, v i d) (aggregate_anchor_margin he v ha hm)
  have hgap : ∀ i j, i ≠ j →
      H ((∑ d, v i d) + ∑ d, v j d) + 3 * ε <
        H (∑ d, v i d) + H (∑ d, v j d) := by
    intro i j hij
    have h := hg i j hij
    linarith
  obtain ⟨f, hf, h1, h2⟩ := aggregate_match (fun j => countScore (B j)) v hv ht hp
    hgap (aggregate_face he v ha)
  refine ⟨f, hf, ?_⟩
  intro i k
  have hB := countScore_decode (B (f i)) (v i) (R i k) k (hinv i k)
  have hA := countScore_decode (A i) (v i) (R i k) k (hinv i k)
  have hd : B (f i) k - A i k =
      ∑ d, R i k d * (countScore (B (f i)) (v i d) - H (v i d)) := by
    rw [← hB, ← hA, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← ha i d]
    ring
  rw [hd]
  exact simplex_tariff (R i k) _ hε (hlo i k) (hhi i k) (hRlo i k) (hRhi i k) (h1 i) (h2 i)

#print axioms aggregate_face
#print axioms aggregate_anchor_margin
#print axioms aggregate_match
#print axioms simplex_tariff
#print axioms aggregate_count_identification

end Svyable.RobustProfile
