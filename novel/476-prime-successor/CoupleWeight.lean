import Opening

/-! Expansion of the two-basis score with an arbitrary prescribed second permutation. -/
namespace Branching.Four
open Finset Matrix Equiv ThreeMarks PrimeRota PrimeRota.Two
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

private lemma second_det {a b : I} (ab : a ≠ b) (B : Matrix I I K) (r : Perm I)
    (L : Latin I) :
    (dualCol (couple a b 1 B r) L.col b).det =
      ((Perm.sign r : ℤ) : K) * ∏ i, B (r i) (L.row b i) := by
  have e : dualCol (couple a b 1 B r) L.col b =
      (diagonal (fun i => B (r i) (L.row b i))).submatrix (r⁻¹ : Perm I) id := by
    ext x j
    by_cases h : x = r j
    · subst x
      simp [dualCol,couple,ab.symm,lock,L.agree]
    · have ne : r.symm x ≠ j := fun e => h (r.symm_apply_eq.mp e)
      simp [dualCol,couple,ab.symm,lock,h,diagonal_apply_ne _ ne]
  rw [e,det_permute,det_diagonal,Perm.sign_inv]

/-- The nonzero summands in the dual expansion are Latin squares whose
first prescribed row is the identity. At the second row a permuted
diagonal determinant supplies the monomial and the placement sign. -/
theorem couple_weight {a b : I} (ab : a ≠ b) (B : Matrix I I K) (r : Perm I) :
    placed (couple a b 1 B r) =
      ((Perm.sign r : ℤ) : K) * ∑ L : PrimeRota.Latin I, if L.row a = 1 then
        (L.score : K) * ((Perm.sign (L.row b) : ℤ) : K) * ∏ i, B (r i) (L.row b i)
      else 0 := by
  have eq (q : Board I) (i : I) (ib : i ≠ b) :
      dualCol (couple a b 1 B r) q i = dualCol (grid a b a b 1 1 : Cells I K) q i := by
    ext x j
    simp [dualCol,couple,grid,ib]
  have wrong_first (q : Board I) (x : I) (e : q x a ≠ x) :
      (dualCol (couple a b 1 B r) q a).det = 0 := by
    rw [eq q a ab]
    exact wrong a b a b 1 1 q x e
  rw [exchange,mul_sum]
  symm
  refine Fintype.sum_of_injective Latin.col ?_ _ _ ?_ ?_
  · intro L M h
    apply Latin.byRow
    intro i j
    rw [L.agree,M.agree,h]
  · intro q h
    apply mul_eq_zero_of_right
    by_cases t : ∀ x, q x a = x
    · by_contra nz
      apply h
      apply missing q b
      intro i ib k l e
      change q k i = q l i at e
      by_contra kl
      have z : (dualCol (couple a b 1 B r) q i).det = 0 := by
        rw [eq q i ib,plain_row _ _ _ _ _ _ _ _ t ib]
        apply det_zero_of_column_eq kl
        intro x
        change (1 : Matrix I I K) x (q k i) = (1 : Matrix I I K) x (q l i)
        rw [e]
      exact nz (prod_eq_zero (mem_univ i) z)
    · obtain ⟨x,hx⟩ := not_forall.mp t
      exact prod_eq_zero (mem_univ a) (wrong_first q x hx)
  · intro L
    by_cases t : L.row a = 1
    · have ha (x : I) : L.col x a = x := by rw [← L.agree,t]; rfl
      have d (i : I) : (dualCol (couple a b 1 B r) L.col i).det =
          ((Perm.sign (L.row i) : ℤ) : K) *
          (if i = b then ((Perm.sign (L.row b) : ℤ) : K) *
            (((Perm.sign r : ℤ) : K) * ∏ j, B (r j) (L.row b j)) else 1) := by
        by_cases e : i = b
        · subst i
          rw [ite_eq_left rfl,second_det ab B r L]
          rcases Int.units_eq_one_or (Perm.sign (L.row b)) with s | s <;> simp [s]
        rw [eq L.col i e,plain_row _ _ _ _ _ _ _ _ ha e,ite_eq_right e,mul_one]
        have u : (fun j => L.col j i) = ⇑(L.row i) := funext fun j => (L.agree i j).symm
        rw [u,det_permute',det_one,mul_one]
      simp only [t,ite_true,d,prod_mul_distrib,prod_ite_eq',mem_univ,Latin.score,sg,
        Int.cast_mul,Int.cast_prod,Int.cast_id]
      ring
    · have f : ¬∀ x, L.col x a = x := by
        intro hx
        exact t (Equiv.ext fun x => (L.agree a x).trans (hx x))
      obtain ⟨x,hx⟩ := not_forall.mp f
      rw [ite_eq_right t,mul_zero,prod_eq_zero (mem_univ a) (wrong_first L.col x hx),mul_zero]

end Branching.Four
#print axioms Branching.Four.couple_weight
