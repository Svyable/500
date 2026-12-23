import Lean
/-!
# Nonnegative residue lift for scalar Sidon energy budgets

A division-free, rationally realizable refinement of the PSD shadow in
A. Voskresenskii, ed78ad7 (December 2026). No donor code is imported.
All weights are natural numerators; see README for the normalization and
limitations (the lift does not represent an actual Sidon set).
-/
namespace ResidueLift

def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumN n f + f n

theorem sumN_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ j < n, f j = g j) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem sumN_single (n r c : Nat) :
    sumN n (fun j => if j = r then c else 0) = if r < n then c else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    by_cases he : n = r
    · subst r
      simp
    · simp only [he, ite_false, Nat.add_zero]
      have h : r < n + 1 ↔ r < n := by omega
      simp only [h]

/-- A common atom assigns one unit to each label; pure atom j
assigns q units to its own label and zero to any other. -/
def color (q r : Nat) : Option Nat → Nat
  | none => 1
  | some j => if j = r then q else 0

theorem pure_mass (q r : Nat) (hr : r < q) :
    sumN q (fun j => color q r (some j)) = q := by
  simp [color, sumN_single, hr]

theorem pure_pair (q r s : Nat) (hr : r < q) :
    sumN q (fun j => color q r (some j) * color q s (some j)) =
      if r = s then q*q else 0 := by
  by_cases h : r = s
  · subst s
    rw [sumN_congr q _ (fun j => if j = r then q*q else 0)]
    · simp [sumN_single, hr]
    · intro j _
      by_cases hj : j = r <;> simp [color, hj]
  · simp only [h, ite_false]
    rw [sumN_congr q _ (fun _ => 0), sumN_zero]
    intro j _
    by_cases hj : j = r
    · subst j
      simp [color, h]
    · simp [color, hj]

/-- Weight q(E-a) on the common atom and weight a on each pure atom.
With actual amplitudes color/q, dividing weighted moments by qE
gives a probability model. -/
def weighted (q E a : Nat) (f : Option Nat → Nat) :=
  q*(E-a)*f none + a*sumN q (fun j => f (some j))

theorem sumN_one (n : Nat) : sumN n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem total_weight (q E a : Nat) (ha : a ≤ E) :
    weighted q E a (fun _ => 1) = q*E := by
  simp only [weighted, Nat.mul_one, sumN_one]
  rw [Nat.mul_comm a q, ← Nat.mul_add, Nat.sub_add_cancel ha]

/-- Every label has the same marginal, exactly 1/q after normalization. -/
theorem equal_marginal (q E a r : Nat) (ha : a ≤ E) (hr : r < q) :
    weighted q E a (color q r) = q*E := by
  simp only [weighted, color, Nat.mul_one]
  rw [show sumN q (fun j => if j = r then q else 0) = q from by
    simp [sumN_single, hr], Nat.mul_comm a q, ← Nat.mul_add, Nat.sub_add_cancel ha]

/-- The Gram entry is completely positive by the displayed nonnegative atom
construction, not merely PSD. The scaling factor here is q. -/
theorem pair_energy (q E a r s : Nat) (hr : r < q) :
    weighted q E a (fun x => color q r x * color q s x) =
      q * ((E-a) + if r = s then q*a else 0) := by
  simp only [weighted, color, Nat.mul_one]
  have hp := pure_pair q r s hr
  simp only [color] at hp
  rw [hp]
  by_cases h : r = s
  · simp [h, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  · simp [h]

def entry (q E B r s : Nat) : Nat :=
  let a := min E B
  E-a + if r = s then q*a else 0

/-- Universal nonnegative lift, including E < B (where the donor's exact
PSD matrix can have negative entries). Diagonal/off-diagonal caps on the
q²-scaled physical Gram matrix. -/
theorem lift_caps (q E H B r s : Nat) (h : E ≤ H+B) :
    entry q E B r s ≤ if r = s then H+q*B else H := by
  have hsmall : min E B ≤ B := Nat.min_le_right _ _
  have hlarge : E - min E B ≤ H := by
    by_cases hb : E ≤ B
    · rw [Nat.min_eq_left hb]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  unfold entry
  by_cases hr : r = s
  · simp only [hr, ite_true]
    exact Nat.add_le_add hlarge (Nat.mul_le_mul_left _ hsmall)
  · simp [hr, hlarge]

/-- The exact weighted realization of every entry of the clipped lift. -/
theorem realize_entry (q E B r s : Nat) (hr : r < q) :
    weighted q E (min E B) (fun x => color q r x * color q s x) =
      q * entry q E B r s := by
  exact pair_energy q E (min E B) r s hr

/-- Multiplying by an arbitrary scalar test value preserves the equal marginal. -/
theorem sumN_mul (n c : Nat) (f : Nat → Nat) :
    sumN n (fun j => c*f j) = c*sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Nat.mul_add]

theorem weighted_mul (q E a c : Nat) (f : Option Nat → Nat) :
    weighted q E a (fun x => c*f x) = c * weighted q E a f := by
  simp [weighted, sumN_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]

theorem common_test (q E a r c : Nat) (ha : a ≤ E) (hr : r < q) :
    weighted q E a (fun x => c*color q r x) = c*(q*E) := by
  rw [weighted_mul, equal_marginal q E a r ha hr]

/-- At a pure atom the total over all labels is q, exactly as at a common atom. -/
theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Nat.succ_mul]

theorem pointwise_partition (q : Nat) (x : Option Nat)
    (hx : ∀ j, x = some j → j < q) :
    sumN q (fun r => color q r x) = q := by
  cases x with
  | none => simp [color, sumN_one]
  | some j =>
    rw [sumN_congr q _ (fun r => if r = j then q else 0)]
    · simp [sumN_single, hx j rfl]
    · intro r _
      by_cases h : r = j
      · simp [color, h]
      · have h' : j ≠ r := Ne.symm h
        simp [color, h, h']

theorem sumN_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun j => f j + g j) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sumN_le (n : Nat) (f g : Nat → Nat)
    (h : ∀ j < n, f j ≤ g j) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [sumN]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

/-- Each row of the q²-scaled Gram has sum qE, hence total q²E. -/
theorem row_energy (q E B r : Nat) (hr : r < q) :
    sumN q (fun s => entry q E B r s) = q*E := by
  have ha := Nat.min_le_left E B
  unfold entry
  rw [sumN_add, sumN_const]
  rw [sumN_congr q (fun s => if r = s then q*min E B else 0)
    (fun s => if s = r then q*min E B else 0)]
  · rw [sumN_single]
    simp only [hr, ite_true, ← Nat.mul_add, Nat.sub_add_cancel ha]
  · intro s _
    by_cases h : r = s
    · simp [h]
    · have h' : s ≠ r := Ne.symm h
      simp [h, h']

/-- The cyclic-shift cap actually holds for every fixed-point-free map,
without a bijectivity hypothesis. -/
theorem offdiag_sum_cap (q E H B : Nat) (σ : Nat → Nat)
    (h : E ≤ H+B) (hf : ∀ r < q, r ≠ σ r) :
    sumN q (fun r => entry q E B r (σ r)) ≤ q*H := by
  rw [← sumN_const q H]
  apply sumN_le
  intro r hr
  simpa [hf r hr] using lift_caps q E H B r (σ r) h

theorem diagonal_sum_cap (q E H B : Nat) (h : E ≤ H+B) :
    sumN q (fun r => entry q E B r r) ≤ q*(H+q*B) := by
  rw [← sumN_const q (H+q*B)]
  apply sumN_le
  intro r _
  simpa using lift_caps q E H B r r h

/-- Sum of every common scalar test across arbitrary finitely many scalar cells. -/
theorem all_common_tests (q E a r n : Nat) (f : Nat → Nat)
    (ha : a ≤ E) (hr : r < q) :
    sumN n (fun i => weighted q E a (fun x => f i*color q r x)) =
      (q*E)*sumN n f := by
  rw [sumN_congr n _ (fun i => (q*E)*f i)]
  · exact sumN_mul n (q*E) f
  · intro i _
    rw [common_test q E a r (f i) ha hr, Nat.mul_comm]

#print axioms row_energy
#print axioms offdiag_sum_cap
#print axioms diagonal_sum_cap
#print axioms all_common_tests

#print axioms pure_mass
#print axioms pure_pair
#print axioms total_weight
#print axioms equal_marginal
#print axioms pair_energy
#print axioms lift_caps
#print axioms realize_entry
#print axioms common_test
#print axioms pointwise_partition
end ResidueLift
