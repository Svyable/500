import MomentTomography

/-!
# Arbitrary-order rectangular ambiguity

The nullspace of signed one-dimensional moment vectors is the exact
obstruction for binary row/column reports in a rectangle, because each
nonzero difference supplies a nonzero row and column and a rank-one
outer-product switch realizes every pair of one-dimensional witnesses.
-/

namespace MomentTomography

open Finset
open scoped BigOperators

/-- Vanishing consecutive moments of orders 0 through k-1. -/
def LowVanish (k : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ d, d < k → moment v d = 0

/-- A nonzero height-one moment switch on one axis. -/
def AxisSwitch (k n : ℕ) : Prop :=
  ∃ v : Fin n → ℤ, Ternary v ∧ LowVanish k v ∧ v ≠ 0

/-- Equal low reports on every row and every column. -/
def SameLowReports (k : ℕ) {m n : ℕ} (P Q : Grid m n) : Prop :=
  (∀ i, LowVanish k (diff P Q i)) ∧ (∀ j, LowVanish k (fun i => diff P Q i j))

/-- Two distinct binary matrices share their low row and column moments. -/
def RectangleSwitch (k m n : ℕ) : Prop :=
  ∃ P Q : Grid m n, P ≠ Q ∧ SameLowReports k P Q

/-- The signed report is exactly equality of ordinary measured moments. -/
theorem sameLowReports_iff (k : ℕ) {m n : ℕ} (P Q : Grid m n) :
    SameLowReports k P Q ↔
      (∀ i d, d < k → moment (fun j => bit (P i j)) d = moment (fun j => bit (Q i j)) d) ∧
      (∀ j d, d < k → moment (fun i => bit (P i j)) d = moment (fun i => bit (Q i j)) d) := by
  have hrow (i : Fin m) (d : ℕ) :
      moment (diff P Q i) d = moment (fun j => bit (P i j)) d -
        moment (fun j => bit (Q i j)) d := moment_sub _ _ _
  have hcol (j : Fin n) (d : ℕ) :
      moment (fun i => diff P Q i j) d = moment (fun i => bit (P i j)) d -
        moment (fun i => bit (Q i j)) d := moment_sub _ _ _
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun i d hd => sub_eq_zero.mp ((hrow i d).symm.trans (hr i d hd)),
      fun j d hd => sub_eq_zero.mp ((hcol j d).symm.trans (hc j d hd))⟩
  · rintro ⟨hr, hc⟩
    exact ⟨fun i d hd => (hrow i d).trans (sub_eq_zero.mpr (hr i d hd)),
      fun j d hd => (hcol j d).trans (sub_eq_zero.mpr (hc j d hd))⟩

theorem lowVanish_scale {n k : ℕ} (c : ℤ) (v : Fin n → ℤ) (h : LowVanish k v) :
    LowVanish k (fun i => c * v i) := by
  intro d hd
  rw [moment_scale, h d hd, mul_zero]

theorem low_witness_reports {m n k : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hu : Ternary u) (hv : Ternary v) (hU : LowVanish k u) (hV : LowVanish k v) :
    SameLowReports k (positiveGrid u v) (negativeGrid u v) := by
  unfold SameLowReports
  rw [diff_witness u v hu hv]
  exact ⟨fun i => lowVanish_scale (u i) v hV,
    fun j => by simpa [outer, mul_comm] using lowVanish_scale (v j) u hU⟩

/-- Exact two-way equivalence at every moment order and every rectangle,
including empty axes and order zero. -/
theorem rectangleSwitch_iff (k m n : ℕ) :
    RectangleSwitch k m n ↔ AxisSwitch k m ∧ AxisSwitch k n := by
  constructor
  · rintro ⟨P, Q, hne, hr, hc⟩
    have hex : ∃ i j, diff P Q i j ≠ 0 := by
      by_contra h
      apply hne ((diff_zero_iff P Q).1 ?_)
      funext i j
      by_contra hz
      exact h ⟨i, j, hz⟩
    obtain ⟨i, j, hd⟩ := hex
    exact ⟨⟨fun k => diff P Q k j, fun k => diff_ternary P Q k j, hc j,
        fun h => hd (congrFun h i)⟩,
      ⟨diff P Q i, diff_ternary P Q i, hr i, fun h => hd (congrFun h j)⟩⟩
  · rintro ⟨⟨u, hu, hU, hneU⟩, ⟨v, hv, hV, hneV⟩⟩
    have hexU : ∃ i, u i ≠ 0 := by
      by_contra h
      apply hneU
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    have hexV : ∃ j, v j ≠ 0 := by
      by_contra h
      apply hneV
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hexU
    obtain ⟨j, hj⟩ := hexV
    refine ⟨positiveGrid u v, negativeGrid u v, ?_, low_witness_reports u v hu hv hU hV⟩
    intro e
    have hd := (diff_zero_iff _ _).2 e
    rw [diff_witness u v hu hv] at hd
    exact mul_ne_zero hi hj (congrFun (congrFun hd i) j)

/-- Zero extension to any larger consecutive axis. -/
def padTo {n m : ℕ} (v : Fin n → ℤ) (i : Fin m) : ℤ :=
  if h : i.val < n then v ⟨i.val, h⟩ else 0

theorem moment_padTo {n m : ℕ} (hn : n ≤ m) (v : Fin n → ℤ) (d : ℕ) :
    moment (padTo v : Fin m → ℤ) d = moment v d := by
  classical
  let S : Finset (Fin m) := univ.map (Fin.castLEEmb hn)
  have hmem (i : Fin m) : i ∈ S ↔ i.val < n := by
    constructor
    · intro hi
      obtain ⟨j, -, rfl⟩ := mem_map.mp hi
      exact j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val, hi⟩, mem_univ _, Fin.ext rfl⟩
  unfold moment
  calc
    _ = ∑ i ∈ S, padTo v i * (i.val : ℤ) ^ d := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hh : ¬ i.val < n := fun h => hi ((hmem i).2 h)
      simp [padTo, hh]
    _ = _ := by
      unfold S
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      simp [padTo, Fin.castLEEmb, Fin.castLE]

theorem axisSwitch_mono {k n m : ℕ} (hn : n ≤ m) (h : AxisSwitch k n) :
    AxisSwitch k m := by
  obtain ⟨v, ht, hz, hne⟩ := h
  refine ⟨padTo v, ?_, ?_, ?_⟩
  · intro i
    unfold padTo
    split
    · exact ht _
    · decide
  · intro d hd
    rw [moment_padTo hn, hz d hd]
  · intro hp
    apply hne
    funext i
    have h := congrFun hp (Fin.castLEEmb hn i)
    simpa [padTo, Fin.castLEEmb, Fin.castLE] using h

/-- A witness at s and failure at s-1 identify the entire axis threshold. -/
theorem axis_threshold {k s : ℕ} (hs : 0 < s) (hwin : AxisSwitch k s)
    (hloss : ¬ AxisSwitch k (s-1)) (n : ℕ) :
    AxisSwitch k n ↔ s ≤ n := by
  constructor
  · intro hn
    by_contra h
    exact hloss (axisSwitch_mono (by omega) hn)
  · intro h
    exact axisSwitch_mono h hwin

theorem rectangle_threshold {k s : ℕ} (hs : 0 < s) (hwin : AxisSwitch k s)
    (hloss : ¬ AxisSwitch k (s-1)) (m n : ℕ) :
    RectangleSwitch k m n ↔ s ≤ m ∧ s ≤ n := by
  rw [rectangleSwitch_iff, axis_threshold hs hwin hloss m, axis_threshold hs hwin hloss n]

#print axioms sameLowReports_iff
#print axioms lowVanish_scale
#print axioms low_witness_reports
#print axioms rectangleSwitch_iff
#print axioms moment_padTo
#print axioms axisSwitch_mono
#print axioms axis_threshold
#print axioms rectangle_threshold

end MomentTomography
