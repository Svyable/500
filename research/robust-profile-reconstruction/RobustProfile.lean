/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the Apache-2.0 license as described in LICENSE.
Quantitative extension of the strict-win/span doubling argument in
Reale and Astra, One more copy, Hexagon 2612.06669v1, section 9.
Independently developed proof; no donor source copied.
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open scoped BigOperators

namespace Svyable.RobustProfile

variable {Q I J D K : Type*} [AddMonoid Q]

/-- All candidate scores stay below the reference plus tolerance, and
some candidate comes within tolerance from below. -/
def Fits (H : Q → ℝ) (B : J → Q →+ ℝ) (ε : ℝ) (q : Q) : Prop :=
  (∀ j, B j q ≤ H q + ε) ∧ ∃ j, H q - ε ≤ B j q

/-- A true envelope includes attainment, not only pointwise upper bounds. -/
def Envelope (A : I → Q →+ ℝ) (H : Q → ℝ) : Prop :=
  ∀ q, (∀ i, A i q ≤ H q) ∧ ∃ i, A i q = H q

theorem envelope_add_eq {A : I → Q →+ ℝ} {H : Q → ℝ}
    (he : Envelope A H) {i : I} {p q : Q}
    (hp : A i p = H p) (hq : A i q = H q) :
    H (p + q) = H p + H q := by
  obtain ⟨j, hj⟩ := (he (p + q)).2
  have h1 := (he p).1 j
  have h2 := (he q).1 j
  have h3 := (he (p + q)).1 i
  rw [map_add] at hj h3
  linarith

/-- Two sufficiently separated anchor measurements cannot use the same
nearly maximizing candidate. The cross measurement prices the separation. -/
theorem distinct_witness {H : Q → ℝ} {B : J → Q →+ ℝ}
    {ε : ℝ} {p q : Q} {j : J}
    (hp : H p - 2 * ε ≤ B j p) (hq : H q - ε ≤ B j q)
    (hs : Fits H B ε (p + q))
    (hgap : H (p + q) + 4 * ε < H p + H q) : False := by
  have h := hs.1 j
  rw [map_add] at h
  linarith

/-- With at most as many candidate profiles as true anchors, doubled
measurements match the entire candidate list and preserve every active
probe up to asymmetric error [-2ε, ε]. -/
theorem robust_match [Fintype I] [Fintype J]
    {H : Q → ℝ} (B : J → Q →+ ℝ) (u : I → Q) (v : I → D → Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hcard : Fintype.card J ≤ Fintype.card I)
    (hu : ∀ i, Fits H B ε (u i))
    (hv : ∀ i d, Fits H B ε (v i d))
    (hs : ∀ i d, Fits H B ε (u i + v i d))
    (hp : ∀ i j, i ≠ j → Fits H B ε (u i + u j))
    (hgap : ∀ i j, i ≠ j → H (u i + u j) + 4 * ε < H (u i) + H (u j))
    (hface : ∀ i d, H (u i + v i d) = H (u i) + H (v i d)) :
    ∃ f : I → J, Function.Bijective f ∧
      ∀ i d, |B (f i) (v i d) - H (v i d)| ≤ 2 * ε := by
  classical
  choose f hf using fun i => (hu i).2
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    exact distinct_witness (by linarith : H (u i) - 2 * ε ≤ B (f i) (u i))
      hj (hp i j hne) (hgap i j hne)
  have hsurj : Function.Surjective f := by
    by_contra h
    exact (not_lt_of_ge hcard) (Fintype.card_lt_of_injective_not_surjective f hinj h)
  refine ⟨f, ⟨hinj, hsurj⟩, ?_⟩
  intro i d
  obtain ⟨b, hb⟩ := (hs i d).2
  have hwb := (hv i d).1 b
  have hub := (hu i).1 b
  rw [map_add, hface i d] at hb
  have hnear : H (u i) - 2 * ε ≤ B b (u i) := by linarith
  obtain ⟨j, hj⟩ := hsurj b
  have hji : j = i := by
    by_contra hne
    have hjL := hf j
    rw [hj] at hjL
    exact distinct_witness hnear hjL (hp i j (Ne.symm hne)) (hgap i j (Ne.symm hne))
  have heq : f i = b := by simpa only [hji] using hj
  rw [← heq] at hb hub hwb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A uniform strict-win margin yields the observable pairwise price. -/
theorem anchor_gap {A : I → Q →+ ℝ} {H : Q → ℝ}
    (he : Envelope A H) (u : I → Q) {γ : ℝ}
    (hm : ∀ i j, i ≠ j → A j (u i) + γ ≤ H (u i)) :
    ∀ i j, i ≠ j → H (u i + u j) + γ ≤ H (u i) + H (u j) := by
  intro i j hij
  obtain ⟨a, ha⟩ := (he (u i + u j)).2
  rw [map_add] at ha
  by_cases hai : a = i
  · subst a
    have h1 := (he (u i)).1 i
    have h2 := hm j i hij.symm
    linarith
  · have h1 := hm i a (Ne.symm hai)
    have h2 := (he (u j)).1 a
    linarith

/-- Actual finite additive profile scores on the nonnegative integer
count lattice. -/
def countScore {L : Type*} [Fintype L] (a : L → ℝ) : (L → ℕ) →+ ℝ where
  toFun q := ∑ l, (q l : ℝ) * a l
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- A checkable left-inverse row transports active-query values to the
actual profile coordinate, including signed coefficients. -/
theorem countScore_decode {L : Type*} [Fintype L] [DecidableEq L] [Fintype D]
    (a : L → ℝ) (v : D → L → ℕ) (R : D → ℝ) (k : L)
    (hi : ∀ l, ∑ d, R d * (v d l : ℝ) = if l = k then 1 else 0) :
    (∑ d, R d * countScore a (v d)) = a k := by
  classical
  change (∑ d, R d * ∑ l, (v d l : ℝ) * a l) = a k
  calc
    _ = ∑ d, ∑ l, R d * ((v d l : ℝ) * a l) := by simp [Finset.mul_sum]
    _ = ∑ l, ∑ d, R d * ((v d l : ℝ) * a l) := Finset.sum_comm
    _ = ∑ l, (∑ d, R d * (v d l : ℝ)) * a l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = a k := by simp [hi]

/-- Explicit conditioning tariff for arbitrary signed reconstruction rows. -/
theorem conditioned_error [Fintype D] (R x : D → ℝ) {ε κ : ℝ}
    (hε : 0 ≤ ε) (hx : ∀ d, |x d| ≤ 2 * ε) (hR : ∑ d, |R d| ≤ κ) :
    |∑ d, R d * x d| ≤ 2 * ε * κ := by
  classical
  calc
    _ ≤ ∑ d, |R d * x d| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d, |R d| * |x d| := by simp only [abs_mul]
    _ ≤ ∑ d, |R d| * (2 * ε) := Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (hx d) (abs_nonneg _)
    _ = (∑ d, |R d|) * (2 * ε) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ε * κ := by
      rw [mul_comm (2 * ε) κ]
      exact mul_le_mul_of_nonneg_right hR (by positivity)

/-- Quantitative inverse theorem on the actual count lattice:
a strict margin > 4ε, a cardinal cap, and explicit inverse rows give
one bijection between the two entire profile lists. -/
theorem robust_count_identification {L : Type*} [Fintype L] [DecidableEq L]
    [Fintype I] [Fintype J] [Fintype D]
    (A : I → L → ℝ) (B : J → L → ℝ) (H : (L → ℕ) → ℝ)
    (u : I → L → ℕ) (v : I → D → L → ℕ) (R : I → L → D → ℝ)
    {ε γ κ : ℝ} (hε : 0 ≤ ε) (hγ : 4 * ε < γ)
    (hcard : Fintype.card J ≤ Fintype.card I)
    (he : Envelope (fun i => countScore (A i)) H)
    (hm : ∀ i j, i ≠ j → countScore (A j) (u i) + γ ≤ H (u i))
    (ha : ∀ i, countScore (A i) (u i) = H (u i))
    (hb : ∀ i d, countScore (A i) (v i d) = H (v i d))
    (hu : ∀ i, Fits H (fun j => countScore (B j)) ε (u i))
    (hv : ∀ i d, Fits H (fun j => countScore (B j)) ε (v i d))
    (hs : ∀ i d, Fits H (fun j => countScore (B j)) ε (u i + v i d))
    (hp : ∀ i j, i ≠ j → Fits H (fun j => countScore (B j)) ε (u i + u j))
    (hi : ∀ i k l, ∑ d, R i k d * (v i d l : ℝ) = if l = k then 1 else 0)
    (hr : ∀ i k, ∑ d, |R i k d| ≤ κ) :
    ∃ f : I → J, Function.Bijective f ∧
      ∀ i k, |B (f i) k - A i k| ≤ 2 * ε * κ := by
  have hg := anchor_gap he u hm
  have hgap : ∀ i j, i ≠ j →
      H (u i + u j) + 4 * ε < H (u i) + H (u j) := by
    intro i j hij
    have h := hg i j hij
    linarith
  have hface : ∀ i d, H (u i + v i d) = H (u i) + H (v i d) :=
    fun i d => envelope_add_eq he (ha i) (hb i d)
  obtain ⟨f, hbij, hf⟩ :=
    robust_match (fun j => countScore (B j)) u v hε hcard hu hv hs hp hgap hface
  refine ⟨f, hbij, ?_⟩
  intro i k
  have hB := countScore_decode (B (f i)) (v i) (R i k) k (hi i k)
  have hA := countScore_decode (A i) (v i) (R i k) k (hi i k)
  have hdiff : B (f i) k - A i k =
      ∑ d, R i k d * (countScore (B (f i)) (v i d) - countScore (A i) (v i d)) := by
    rw [← hB, ← hA, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hdiff]
  apply conditioned_error (R i k) _ hε _ (hr i k)
  intro d
  rw [hb i d]
  exact hf i d

#print axioms envelope_add_eq
#print axioms distinct_witness
#print axioms robust_match
#print axioms anchor_gap
#print axioms countScore_decode
#print axioms conditioned_error
#print axioms robust_count_identification

end Svyable.RobustProfile
