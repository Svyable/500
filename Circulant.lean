module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A signed sum for normalized complete mappings. -/
namespace PrimeRota
open Matrix Finset Equiv
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "Mat" => Matrix F F F

def stepM (s : Finset F) : Mat := circulant (fun i => if i ∈ s then 1 else 0)

theorem step_apply (s : Finset F) (x y : F) :
    stepM s x y = if x - y ∈ s then 1 else 0 := rfl

theorem step_mul (s : Finset F) (A : Mat) (x y : F) :
    (stepM s * A) x y = ∑ d : F, if d ∈ s then A (x-d) y else 0 := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun i => ?_
  simp [step_apply]

private theorem shift_pow (a : F) (k : ℕ) (x y : F) :
    (stepM {a} ^ k) x y = if x - y = k • a then 1 else 0 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply, sub_eq_zero]
  | succ k ih =>
    rw [pow_succ', step_mul]
    simp only [mem_singleton, sum_ite_eq', mem_univ, ite_true, ih, succ_nsmul]
    simp only [show x - a - y = x - y - a by abel, sub_eq_iff_eq_add]

theorem step_pow (s : Finset F) : stepM s ^ p = (s.card : F) • (1 : Mat) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : stepM (∅ : Finset F) = 0 := by ext; simp [step_apply]
    simp [h, zero_pow hp.out.ne_zero]
  | @insert a s ha ih =>
    have h : stepM (insert a s) = stepM {a} + stepM s := by
      ext i j
      by_cases he : i-j = a
      · simp [step_apply, he, ha]
      · simp [step_apply, he]
    have comm : Commute (stepM {a}) (stepM s) := circulant_mul_comm _ _
    have sh : stepM {a} ^ p = (1 : Mat) := by
      ext i j
      simp [shift_pow, nsmul_eq_mul, Matrix.one_apply, sub_eq_zero]
    rw [h, comm.add_pow_prime_eq hp.out, ih, sh, card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul]
    have z : (p : Mat) = 0 := by
      rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul F, ZMod.natCast_self, zero_smul]
    rw [z, zero_mul, zero_mul, zero_mul, add_zero, add_comm]

theorem step_det (s : Finset F) : (stepM s).det = (s.card : F) := by
  have h := congrArg Matrix.det (step_pow s)
  simpa only [det_pow, ZMod.pow_card, det_smul, ZMod.card, det_one, mul_one] using h

def pin (s : Finset F) : Mat := (stepM s).updateCol 0 ((1 : Mat).col 0)

/-- The pinned determinant counts closed walks of length p-1. -/
theorem minor (s : Finset F) (hz : 0 ∉ s) : (pin s).det = (stepM s ^ (p - 1)) 0 0 := by
  have pos := hp.out.two_le
  by_cases h : s = ∅
  · subst s
    have z : stepM (∅ : Finset F) = 0 := by ext; simp [step_apply]
    rw [z, zero_pow (by omega : p - 1 ≠ 0)]
    exact det_eq_zero_of_column_eq_zero 1 (by simp [pin, z, Matrix.updateCol_ne])
  have lt : s.card < p := by
    simpa [ZMod.card] using card_lt_univ_of_notMem hz
  have ne : (s.card : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr (nonempty_iff_ne_empty.mpr h)) lt
  let A := stepM s
  let v : F → F := fun i => (A ^ (p - 1)) i 0
  have e : (fun k => ∑ i, (v i) • A k i) = (s.card : F) • (1 : Mat).col 0 := by
    funext k
    calc
      _ = (A * A ^ (p - 1)) k 0 := by simp [Matrix.mul_apply, v, mul_comm]
      _ = _ := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        unfold A
        rw [step_pow]
        rfl
  have eq := det_updateCol_sum A 0 v
  rw [e, det_updateCol_smul, smul_eq_mul] at eq
  unfold A at eq
  rw [step_det, mul_comm (v 0)] at eq
  exact mul_left_cancel₀ ne eq

theorem words (s : Finset F) (k : ℕ) (x y : F) :
    (stepM s ^ k) x y =
    ∑ f : Fin k → F, if (∀ i, f i ∈ s) ∧ ∑ i, f i = x-y then 1 else 0 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply, eq_comm, sub_eq_zero]
  | succ k ih =>
    rw [pow_succ', step_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => F)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ∈ s
    · rw [ite_eq_left h, ih]
      refine sum_congr rfl fun f _ => ?_
      simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.sum_univ_succ, h, true_and]
      simp only [show x - d - y = x-y-d by abel, eq_sub_iff_add_eq, add_comm d]
    · simp [Fin.forall_fin_succ, h]

end PrimeRota
