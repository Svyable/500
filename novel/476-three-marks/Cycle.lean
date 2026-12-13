import Pair
import Tensor

namespace LastPair
open Matrix Equiv Finset ThreeMarks
variable {K : Type*} [Field K]

private lemma rigid (p : Perm D) (he : Perm.sign p = 1)
    (h : ∀ j, p j = j ∨ p j = j + 1) : p = 1 := by
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (p : D → D) ≠ id from fun e => hn (Equiv.ext (congrFun e)))
  have step (j : D) (hj : p j = j + 1) : p (j + 1) = j + 1 + 1 :=
    (h _).resolve_left fun e => (by decide : ∀ x : D, x + 1 ≠ x) j
      (p.injective (e.trans hj.symm))
  have h0 := (h i).resolve_left hi
  have h1 := step _ h0
  have h2 := step _ h1
  have h3 := step _ h2
  have h4 := step _ h3
  have h5 := step _ h4
  have e : p = finRotate 6 := by
    ext j : 1
    rw [finRotate_apply]
    have all : ∀ i j : D, j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 ∨
        j = i+1+1+1+1 ∨ j = i+1+1+1+1+1 := by decide
    rcases all i j with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  rw [e, sign_finRotate] at he
  exact (by decide : (-1:ℤˣ)^(6-1) ≠ 1) he

lemma sign_ne (p : Perm D) : ((Perm.sign p : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (Perm.sign p) with e | e <;> simp [e]

def CycleSupport (W : D → M K) : Prop :=
  (∀ j, W j j (j+1) ≠ 0) ∧
  ∀ j r t, W j r t ≠ 0 →
    j.val + (j+1).val ≤ r.val + t.val ∧
    (j.val + (j+1).val = r.val + t.val → r = j ∨ r = j+1)

theorem cycle (W : D → M K) (hw : CycleSupport W) : half W 1 ≠ 0 := by
  have only (p q : Perm D) (he : Perm.sign p = 1)
      (hn : ∏ j, W j (p j) (q j) ≠ 0) : p = 1 ∧ q = finRotate 6 := by
    have b (j : D) := hw.2 j _ _ (prod_ne_zero_iff.mp hn j (mem_univ j))
    have eq : ∀ j ∈ (univ : Finset D), j.val + (j+1).val = (p j).val + (q j).val := by
      apply (sum_eq_sum_iff_of_le fun j _ => (b j).1).mp
      simp only [sum_add_distrib, ← finRotate_apply]
      rw [Equiv.sum_comp p Fin.val, Equiv.sum_comp q Fin.val, Equiv.sum_comp (finRotate 6) Fin.val]
    have ep := rigid p he fun j => (b j).2 (eq j (mem_univ j))
    subst p
    refine ⟨rfl, Equiv.ext fun j => Fin.ext ?_⟩
    rw [finRotate_apply]
    exact (Nat.add_left_cancel (eq j (mem_univ j))).symm
  simp only [half, normals, one_mul, det_apply', of_apply]
  rw [sum_eq_single (1 : Perm D)]
  · rw [ite_eq_left (map_one _), sum_eq_single (finRotate 6)]
    · exact mul_ne_zero (sign_ne _) (prod_ne_zero_iff.mpr fun j _ => by
        rw [finRotate_apply]; exact hw.1 j)
    · intro q _ nq
      by_contra h
      exact nq (only 1 q (map_one _) (right_ne_zero_of_mul h)).2
    · simp
  · intro p _ np
    split
    · next he =>
      apply sum_eq_zero
      intro q _
      by_contra h
      exact np (only p q he (right_ne_zero_of_mul h)).1
    · rfl
  · simp

end LastPair
#print axioms LastPair.cycle
