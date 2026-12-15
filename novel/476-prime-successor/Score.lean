import Marks

namespace ThreeMarks.Triangle
open Matrix Finset
variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I] (t : Triangle I K)

def score (i j k : I) : K :=
  5 - 3 * (t.X i j * t.A j i + t.Y j k * t.B k j + t.Z k i * t.C i k) +
    2 * (t.X i j * t.Y j k * t.Z k i + t.C i k * t.B k j * t.A j i)

lemma rotate_score (i j k : I) : t.rotate.score j k i = t.score i j k := by
  simp only [score, rotate]
  ring

omit [DecidableEq I] in
private lemma ip_sum {M N P : Matrix I I K} (eq : M * N = P) (i j : I) :
    ∑ k, M i k * N k j = P i j := by rw [← Matrix.mul_apply, eq]

lemma marginal_score (size : (Fintype.card I : K) = 1) (i j : I) :
    ∑ k, t.score i j k = t.X i j * t.A j i - 1 := by
  have e : ∑ k, t.Z k i * t.C i k = 1 := by
    simpa only [mul_comm, one_apply_eq] using ip_sum t.cz i i
  simp only [score, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, size,
    ip_sum t.yb j j, one_apply_eq, e, mul_assoc (t.X i j) (t.Y j _),
    ← sum_mul, ip_sum t.yz j i, ip_sum t.cb i j]
  ring


lemma pairs (size : (Fintype.card I : K) = 1)
    (h : ∀ i j k, t.score i j k = 0) (i j : I) : t.X i j * t.A j i = 1 := by
  have e := t.marginal_score size i j
  simp only [h,sum_const_zero] at e
  exact sub_eq_zero.mp e.symm

lemma cycles (odd : (2 : K) ≠ 0) (size : (Fintype.card I : K) = 1)
    (h : ∀ i j k, t.score i j k = 0) (i j k : I) :
    t.X i j * t.Y j k * t.Z k i = 1 := by
  have h' : ∀ a b c, t.rotate.score a b c = 0 := fun a b c =>
    (t.rotate_score c a b).trans (h c a b)
  have pair₁ := t.pairs size h i j
  have pair₂ : t.Y j k * t.B k j = 1 := t.rotate.pairs size h' j k
  have pair₃ : t.Z k i * t.C i k = 1 :=
    t.rotate.rotate.pairs size (fun a b c =>
      (t.rotate.rotate_score c a b).trans (h' c a b)) k i
  let u := t.X i j * t.Y j k * t.Z k i
  let v := t.C i k * t.B k j * t.A j i
  have uv : u * v = 1 := by
    calc
      _ = (t.X i j * t.A j i) * (t.Y j k * t.B k j) * (t.Z k i * t.C i k) := by
        unfold u v
        ring
      _ = 1 := by rw [pair₁, pair₂, pair₃]; simp
  have s : 5 - 3 * (1 + 1 + 1) + 2 * (u + v) = 0 := by
    simpa only [score, pair₁, pair₂, pair₃] using h i j k
  have root : u + v = 2 := by
    apply mul_left_cancel₀ odd
    calc
      _ = (5 - 3 * (1 + 1 + 1) + 2 * (u + v)) + 2 * 2 := by ring
      _ = _ := by rw [s,zero_add]
  have sq : (u - 1)^2 = 0 := by
    calc
      _ = u * ((u + v) - 2) - u * v + 1 := by ring
      _ = 0 := by rw [root,uv]; ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)

theorem score_ne [Nontrivial I] (odd : (2 : K) ≠ 0) (size : (Fintype.card I : K) = 1) :
    ∃ i j k, t.score i j k ≠ 0 := by
  by_contra! h
  obtain ⟨i,l,hil⟩ := exists_pair_ne I
  have rows (j : I) : t.X i j * t.Z i i = t.X l j * t.Z i l := by
    have nz : t.Y j i ≠ 0 := by
      intro zero
      have q := t.cycles odd size h i j i
      rw [zero, mul_zero, zero_mul] at q
      exact zero_ne_one q
    apply mul_right_cancel₀ nz
    rw [mul_right_comm, mul_right_comm (t.X l j), t.cycles odd size h, t.cycles odd size h]
  have null : t.Z i i = 0 := by
    calc
      _ = (∑ j, t.X i j * t.A j i) * t.Z i i := by rw [ip_sum t.xa, one_apply_eq, one_mul]
      _ = (∑ j, t.X l j * t.A j i) * t.Z i l := by
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun j _ => by rw [mul_right_comm, rows, mul_right_comm]
      _ = 0 := by rw [ip_sum t.xa, one_apply_ne hil.symm, zero_mul]
  have q := t.cycles odd size h i i i
  rw [null, mul_zero] at q
  exact zero_ne_one q

end ThreeMarks.Triangle
#print axioms ThreeMarks.Triangle.score_ne
