module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite integer shift quotient

Motivated by OpenAI, *Synthetic arithmetic cohomology II: Comparison to Galois
cohomology* (25 December 2026), the finite approximants `aI-N_n`:
https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5253-L5277.

We use the transposed (lower shift) orientation. Its relations identify
`e_(i+1) = a e_i` and `a e_(n-1) = 0`. The weight of coordinate `i` is
`a^i`. The proof is a constructive elimination of the last coordinate,
not a synthetic rank-limit or completion theorem.
-/

open scoped BigOperators Matrix

namespace FiniteShiftQuotient

/-- Evaluation of an integer signal at the power weights. -/
def weighted (a : ℤ) {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, a ^ i.val * x i

/-- The boundary coordinate, zero for the empty signal. -/
def boundary : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, x => x (Fin.last n)

/-- The lower-shift transform: at each coordinate multiply by `a` and subtract
the preceding coordinate; the missing predecessor at the first row is zero. -/
def shift (a : ℤ) : (n : ℕ) → (Fin n → ℤ) → Fin n → ℤ
  | 0, x => x
  | n + 1, x =>
    Fin.snoc (shift a n (Fin.init x)) (a * x (Fin.last n) - boundary n (Fin.init x))

theorem weighted_snoc (a : ℤ) {n : ℕ} (x : Fin n → ℤ) (c : ℤ) :
    weighted a (Fin.snoc x c) = weighted a x + a ^ n * c := by
  simp [weighted, Fin.sum_univ_castSucc]

theorem weighted_last (a : ℤ) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    weighted a x = weighted a (Fin.init x) + a ^ n * x (Fin.last n) := by
  rw [← weighted_snoc, Fin.snoc_init_self]

/-- All intermediate coordinates cancel: the weighted residue of a shift is exactly
the modulus times the final coordinate, including the empty case. -/
theorem weighted_shift (a : ℤ) :
    ∀ (n : ℕ) (x : Fin n → ℤ), weighted a (shift a n x) = a ^ n * boundary n x
  | 0, x => by simp [weighted, shift, boundary]
  | n + 1, x => by
    rw [shift, weighted_snoc, weighted_shift a n]
    simp only [boundary, pow_succ]
    ring

/-- Constructive elimination: prescribe a possible weighted quotient `c`, peel
off the last equation, and solve the shorter signal. The solver returns both the
input and its exact terminal coordinate. No nonzero hypothesis on `a` is needed. -/
theorem solve_with_boundary (a : ℤ) :
    ∀ (n : ℕ) (x : Fin n → ℤ) (c : ℤ), weighted a x = a ^ n * c →
      ∃ z : Fin n → ℤ, shift a n z = x ∧ boundary n z = c
  | 0, x, c, h => by
    have hc : c = 0 := by simpa [weighted] using h.symm
    exact ⟨x, rfl, hc.symm⟩
  | n + 1, x, c, h => by
    let d := a * c - x (Fin.last n)
    have hp : weighted a (Fin.init x) = a ^ n * d := by
      calc
        weighted a (Fin.init x) = weighted a x - a ^ n * x (Fin.last n) := by
          rw [weighted_last]
          ring
        _ = a ^ n * d := by rw [h, pow_succ]; dsimp [d]; ring
    obtain ⟨z, hz, hb⟩ := solve_with_boundary a n (Fin.init x) d hp
    refine ⟨Fin.snoc z c, ?_, ?_⟩
    · rw [shift, Fin.init_snoc, Fin.snoc_last, hz, hb]
      have he : a * c - d = x (Fin.last n) := by dsimp [d]; ring
      rw [he, Fin.snoc_init_self]
    · simp [boundary]

/-- Exact arithmetic feasibility for arbitrary finite signals. -/
theorem shift_solvable_iff_dvd (a : ℤ) (n : ℕ) (x : Fin n → ℤ) :
    (∃ z : Fin n → ℤ, shift a n z = x) ↔ a ^ n ∣ weighted a x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨boundary n z, weighted_shift a n z⟩
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz, _⟩ := solve_with_boundary a n x c hc
    exact ⟨z, hz⟩

/-- Native modular residue, on the same `ZMod (a^n)` carrier as the cyclic quotient. -/
def residue (a n : ℕ) (x : Fin n → ℤ) : ZMod (a ^ n) :=
  (weighted (a : ℤ) x : ZMod (a ^ n))

/-- A finite integer signal is an exact lower-shift image iff its native modular
residue vanishes. This includes `a=0` and the empty signal. -/
theorem shift_solvable_iff_residue_zero (a n : ℕ) (x : Fin n → ℤ) :
    (∃ z : Fin n → ℤ, shift (a : ℤ) n z = x) ↔ residue a n x = 0 := by
  rw [shift_solvable_iff_dvd, residue, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

/-- A native lower bidiagonal integer matrix, the transpose of the paper's upper-shift
orientation. The diagonal is `a`, the immediately subdiagonal entries are `-1`. -/
def shiftMatrix (a : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val = j.val then a else if i.val = j.val + 1 then -1 else 0

/-- The determinant of the finite shift approximant is exactly `a^n`. -/
theorem shiftMatrix_det (a : ℤ) (n : ℕ) : (shiftMatrix a n).det = a ^ n := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [shiftMatrix]
  · intro i j hij
    change i.val < j.val at hij
    have h₁ : i.val ≠ j.val := by omega
    have h₂ : i.val ≠ j.val + 1 := by omega
    simp [shiftMatrix, h₁, h₂]

private theorem top_right_zero (a : ℤ) {n : ℕ} (i : Fin n) :
    shiftMatrix a (n + 1) i.castSucc (Fin.last n) = 0 := by
  have hi := i.isLt
  simp [shiftMatrix, show i.val ≠ n by omega, show i.val ≠ n + 1 by omega]

/-- The off-diagonal part of the last row reads the negated boundary value. -/
private theorem bottom_previous (a : ℤ) (n : ℕ) (x : Fin n → ℤ) :
    (∑ j : Fin n, shiftMatrix a (n + 1) (Fin.last n) j.castSucc * x j) =
      -boundary n x := by
  cases n with
  | zero => simp [boundary]
  | succ n =>
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [shiftMatrix, boundary]
    · intro j _ hj
      have hjn : j.val ≠ n := by
        intro h
        apply hj
        apply Fin.ext
        simpa using h
      have h₁ : n + 1 ≠ j.val := by have := j.isLt; omega
      have h₂ : n + 1 ≠ j.val + 1 := by omega
      simp [shiftMatrix, h₁, h₂]
    · simp

/-- The recursive elimination is a proof about the actual native matrix-vector product,
not a parallel abstract carrier. -/
theorem shiftMatrix_mulVec (a : ℤ) :
    ∀ (n : ℕ) (x : Fin n → ℤ), shiftMatrix a n *ᵥ x = shift a n x
  | 0, x => Subsingleton.elim _ _
  | n + 1, x => by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (∑ j : Fin (n + 1), shiftMatrix a (n + 1) (Fin.last n) j * x j) = _
      rw [Fin.sum_univ_castSucc]
      change (∑ j : Fin n, shiftMatrix a (n + 1) (Fin.last n) j.castSucc * Fin.init x j) +
        shiftMatrix a (n + 1) (Fin.last n) (Fin.last n) * x (Fin.last n) = _
      rw [bottom_previous, shift, Fin.snoc_last]
      simp [shiftMatrix]
      ring
    · change (∑ k : Fin (n + 1), shiftMatrix a (n + 1) j.castSucc k * x k) = _
      rw [Fin.sum_univ_castSucc, top_right_zero, zero_mul, add_zero, shift, Fin.snoc_castSucc]
      change (shiftMatrix a n *ᵥ Fin.init x) j = shift a n (Fin.init x) j
      rw [shiftMatrix_mulVec a n]

/-- Native matrix-image solvability, in precisely the cyclic residue carrier. -/
theorem matrix_solvable_iff_residue_zero (a n : ℕ) (x : Fin n → ℤ) :
    (∃ z : Fin n → ℤ, shiftMatrix (a : ℤ) n *ᵥ z = x) ↔ residue a n x = 0 := by
  simp only [shiftMatrix_mulVec, shift_solvable_iff_residue_zero]

/-- Weighted residue as an additive homomorphism. -/
def residueHom (a n : ℕ) : (Fin n → ℤ) →+ ZMod (a ^ n) where
  toFun := residue a n
  map_zero' := by simp [residue, weighted]
  map_add' x y := by simp [residue, weighted, mul_add, Finset.sum_add_distrib]

/-- Every residue is attained by putting an integer lift in the first coordinate.
In the empty case the modulus is one. -/
theorem residueHom_surjective (a n : ℕ) : Function.Surjective (residueHom a n) := by
  cases n with
  | zero =>
    haveI : Subsingleton (ZMod (a ^ 0)) := by
      simpa using (inferInstance : Subsingleton (ZMod 1))
    intro y
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
    intro y
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
    let x : Fin (n + 1) → ℤ := fun i => if i = 0 then k else 0
    refine ⟨x, ?_⟩
    change (weighted (a : ℤ) x : ZMod (a ^ (n + 1))) = _
    have hx : weighted (a : ℤ) x = k := by
      simp [weighted, x, mul_ite]
    rw [hx]

/-- The image used in the native additive cokernel. -/
abbrev shiftImage (a : ℤ) (n : ℕ) : AddSubgroup (Fin n → ℤ) :=
  (shiftMatrix a n).mulVecLin.toAddMonoidHom.range

/-- The native matrix image is literally the kernel of the native modular signal map. -/
theorem shiftImage_eq_ker (a n : ℕ) :
    shiftImage (a : ℤ) n = (residueHom a n).ker := by
  ext x
  change (∃ z : Fin n → ℤ, shiftMatrix (a : ℤ) n *ᵥ z = x) ↔ residue a n x = 0
  exact matrix_solvable_iff_residue_zero a n x

/-- The actual additive cokernel of the finite integer approximant is cyclic. -/
noncomputable def cokerEquivZMod (a n : ℕ) :
    ((Fin n → ℤ) ⧸ shiftImage (a : ℤ) n) ≃+ ZMod (a ^ n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (shiftImage_eq_ker a n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (residueHom a n)
      (residueHom_surjective a n))

/-- In particular the cokernel has order `a^n` for positive `a`. The `Nat.card`
statement also handles zero (an infinite quotient at positive depth) and the empty signal. -/
theorem coker_card (a n : ℕ) :
    Nat.card ((Fin n → ℤ) ⧸ shiftImage (a : ℤ) n) = a ^ n :=
  (Nat.card_congr (cokerEquivZMod a n).toEquiv).trans (Nat.card_zmod _)

/-- Equality of two finite observations is precisely an integer shift relation. -/
theorem equal_residue_iff_difference (a n : ℕ) (x y : Fin n → ℤ) :
    residue a n x = residue a n y ↔
      ∃ z : Fin n → ℤ, shiftMatrix (a : ℤ) n *ᵥ z = x - y := by
  rw [matrix_solvable_iff_residue_zero]
  change residueHom a n x = residueHom a n y ↔ residueHom a n (x - y) = 0
  rw [map_sub, sub_eq_zero]

/-- The denominator criterion for an integer multiple of a signal, the finite-stage
integrality test used in the approximation argument. -/
theorem scaled_solvable_iff_dvd (a n : ℕ) (m : ℤ) (x : Fin n → ℤ) :
    (∃ z : Fin n → ℤ, shiftMatrix (a : ℤ) n *ᵥ z = fun i => m * x i) ↔
      (a : ℤ) ^ n ∣ m * weighted (a : ℤ) x := by
  simp only [shiftMatrix_mulVec, shift_solvable_iff_dvd]
  have hw : weighted (a : ℤ) (fun i => m * x i) = m * weighted (a : ℤ) x := by
    simp [weighted, Finset.mul_sum, mul_left_comm]
  rw [hw]

/-- Regression: the first column of the two-dimensional radix-two shift is integral. -/
theorem two_depth_relation :
    residue 2 2 (fun i : Fin 2 => if i = 0 then 2 else -1) = 0 := by
  decide

/-- Regression: the first basis signal is not in the radix-two shift image. -/
theorem two_depth_obstruction :
    residue 2 2 (fun i : Fin 2 => if i = 0 then 1 else 0) ≠ 0 := by
  decide

end FiniteShiftQuotient


#print axioms FiniteShiftQuotient.weighted
#print axioms FiniteShiftQuotient.boundary
#print axioms FiniteShiftQuotient.shift
#print axioms FiniteShiftQuotient.weighted_snoc
#print axioms FiniteShiftQuotient.weighted_last
#print axioms FiniteShiftQuotient.weighted_shift
#print axioms FiniteShiftQuotient.solve_with_boundary
#print axioms FiniteShiftQuotient.shift_solvable_iff_dvd
#print axioms FiniteShiftQuotient.residue
#print axioms FiniteShiftQuotient.shift_solvable_iff_residue_zero
#print axioms FiniteShiftQuotient.shiftMatrix
#print axioms FiniteShiftQuotient.shiftMatrix_det
#print axioms FiniteShiftQuotient.shiftMatrix_mulVec
#print axioms FiniteShiftQuotient.matrix_solvable_iff_residue_zero
#print axioms FiniteShiftQuotient.residueHom
#print axioms FiniteShiftQuotient.residueHom_surjective
#print axioms FiniteShiftQuotient.shiftImage
#print axioms FiniteShiftQuotient.shiftImage_eq_ker
#print axioms FiniteShiftQuotient.cokerEquivZMod
#print axioms FiniteShiftQuotient.coker_card
#print axioms FiniteShiftQuotient.equal_residue_iff_difference
#print axioms FiniteShiftQuotient.scaled_solvable_iff_dvd
#print axioms FiniteShiftQuotient.two_depth_relation
#print axioms FiniteShiftQuotient.two_depth_obstruction
