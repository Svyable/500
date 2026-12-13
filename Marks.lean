module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A cubic obstruction for three bases. Rows are vectors, columns of
the inverse are the dual functionals. -/
namespace ThreeMarks
open Matrix Finset

variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I]

/-- X,Y,Z give the changes of frame along the triangle.
A,B,C give the reverse changes. -/
structure Triangle (I : Type) [Fintype I] [DecidableEq I] (K : Type*) [Field K] where
  X : Matrix I I K
  Y : Matrix I I K
  Z : Matrix I I K
  A : Matrix I I K
  B : Matrix I I K
  C : Matrix I I K
  xa : X * A = 1
  yb : Y * B = 1
  zc : Z * C = 1
  ax : A * X = 1
  by' : B * Y = 1
  cz : C * Z = 1
  yz : Y * Z = A
  cb : C * B = X
  zx : Z * X = B
  ac : A * C = Y
  xy : X * Y = C
  ba : B * A = Z

namespace Triangle
variable (t : Triangle I K)

def cubic (i j k : I) : K :=
  t.X i j * t.A j i + t.Y j k * t.B k j + t.Z k i * t.C i k +
    t.X i j * t.Y j k * t.Z k i + t.C i k * t.B k j * t.A j i

def rotate : Triangle I K where
  X := t.Y
  Y := t.Z
  Z := t.X
  A := t.B
  B := t.C
  C := t.A
  xa := t.yb
  yb := t.zc
  zc := t.xa
  ax := t.by'
  by' := t.cz
  cz := t.ax
  yz := t.zx
  cb := t.ac
  zx := t.xy
  ac := t.ba
  xy := t.yz
  ba := t.cb

lemma rotate_cubic (i j k : I) : t.rotate.cubic j k i = t.cubic i j k := by
  simp only [cubic, rotate]
  ring

omit [DecidableEq I] in
private lemma entry {M N P : Matrix I I K} (eq : M * N = P) (i j : I) :
    ∑ k, M i k * N k j = P i j := by rw [← Matrix.mul_apply, eq]

lemma marginal (size : (Fintype.card I : K) = 1) (i j : I) :
    ∑ k, t.cubic i j k = 2 + 3 * (t.X i j * t.A j i) := by
  have e : ∑ k, t.Z k i * t.C i k = 1 := by
    simpa only [mul_comm, one_apply_eq] using entry t.cz i i
  simp only [cubic, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, size,
    entry t.yb j j, one_apply_eq, e, mul_assoc (t.X i j) (t.Y j _),
    ← sum_mul, ← mul_sum, entry t.yz j i, entry t.cb i j]
  ring

variable [CharP K 5]
private lemma five : (5 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 5

lemma unit_pairs (size : (Fintype.card I : K) = 1)
    (h : ∀ i j k, t.cubic i j k = 0) (i j : I) : t.X i j * t.A j i = 1 := by
  have e := t.marginal size i j
  simp only [h, sum_const_zero] at e
  calc
    _ = 2 * (2 + 3 * (t.X i j * t.A j i)) - 5 * (1 + t.X i j * t.A j i) + 1 := by ring
    _ = 1 := by rw [← e, five]; simp

lemma unit_cycles (size : (Fintype.card I : K) = 1)
    (h : ∀ i j k, t.cubic i j k = 0) (i j k : I) :
    t.X i j * t.Y j k * t.Z k i = 1 := by
  have h' : ∀ a b c, t.rotate.cubic a b c = 0 := fun a b c =>
    (t.rotate_cubic c a b).trans (h c a b)
  have pair₁ := t.unit_pairs size h i j
  have pair₂ : t.Y j k * t.B k j = 1 := t.rotate.unit_pairs size h' j k
  have pair₃ : t.Z k i * t.C i k = 1 :=
    t.rotate.rotate.unit_pairs size (fun a b c =>
      (t.rotate.rotate_cubic c a b).trans (h' c a b)) k i
  let u := t.X i j * t.Y j k * t.Z k i
  let v := t.C i k * t.B k j * t.A j i
  have uv : u * v = 1 := by
    calc
      _ = (t.X i j * t.A j i) * (t.Y j k * t.B k j) * (t.Z k i * t.C i k) := by
        unfold u v
        ring
      _ = 1 := by rw [pair₁, pair₂, pair₃]; simp
  have s : 1 + 1 + 1 + u + v = 0 := by
    simpa only [cubic, pair₁, pair₂, pair₃] using h i j k
  have sq : (u - 1)^2 = 0 := by
    calc
      _ = u * (1 + 1 + 1 + u + v) - 5 * u - u * v + 1 := by ring
      _ = 0 := by rw [s, five, uv]; ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)

theorem exists_ne [Nontrivial I] (size : (Fintype.card I : K) = 1) :
    ∃ i j k, t.cubic i j k ≠ 0 := by
  by_contra! h
  obtain ⟨i,l,hil⟩ := exists_pair_ne I
  have rows (j : I) : t.X i j * t.Z i i = t.X l j * t.Z i l := by
    have nz : t.Y j i ≠ 0 := by
      intro zero
      have q := t.unit_cycles size h i j i
      rw [zero, mul_zero, zero_mul] at q
      exact zero_ne_one q
    apply mul_right_cancel₀ nz
    rw [mul_right_comm, mul_right_comm (t.X l j), t.unit_cycles size h, t.unit_cycles size h]
  have null : t.Z i i = 0 := by
    calc
      _ = (∑ j, t.X i j * t.A j i) * t.Z i i := by rw [entry t.xa, one_apply_eq, one_mul]
      _ = (∑ j, t.X l j * t.A j i) * t.Z i l := by
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun j _ => by rw [mul_right_comm, rows, mul_right_comm]
      _ = 0 := by rw [entry t.xa, one_apply_ne hil.symm, zero_mul]
  have q := t.unit_cycles size h i i i
  rw [null, mul_zero] at q
  exact zero_ne_one q

end Triangle
end ThreeMarks
