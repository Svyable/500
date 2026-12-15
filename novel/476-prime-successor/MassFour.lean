import MoveFour
import FourOrders

/-! In order four, the signed Latin coefficient of each derangement becomes
one in characteristic three. The six completions in OrderFour suffice. -/
namespace Branching.Four
open Equiv Finset PrimeRota PrimeRota.Latin PrimeRota.Two.Four
open scoped Classical

private noncomputable def weight (d : Perm J) :=
  mass (fun T : Latin J => T.row 0 = 1 ∧ T.row 1 = d)

/-- With the first two images of the second row fixed to 2 and 3, the
third image distinguishes the two possible rows. -/
private lemma weight_pattern (q : Fin 6) :
    weight (R q 1) = ∑ n : Fin 6, if R n 1 2 = R q 1 2 then (1 : ℤ) else 0 := by
  have distinguish : ∀ n m : Fin 6, R n 1 2 = R m 1 2 → ∀ j, R n 1 j = R m 1 j :=
    by decide
  unfold weight mass
  symm
  refine Fintype.sum_of_injective L inj _ _ ?_ ?_
  · intro T miss
    split
    · rename_i h
      obtain ⟨n,e⟩ := exhaust T h.1 (by rw [h.2, (pattern q).2.1])
        (by rw [h.2, (pattern q).2.2])
      exact (miss ⟨n,e.symm⟩).elim
    · rfl
  · intro n
    have c : ((L n).row 0 = 1 ∧ (L n).row 1 = R q 1) ↔ R n 1 2 = R q 1 2 :=
      ⟨fun h => DFunLike.congr_fun h.2 2,
       fun h => ⟨(pattern n).1, Equiv.ext (distinguish n q h)⟩⟩
    simp only [c, PrimeRota.Two.Four.sign]

private lemma weight_conj (d c : Perm J) : weight (c * d * c⁻¹) = weight d := by
  symm
  apply mass_equiv (I := J) (by simp [J]; exact ⟨2,rfl⟩) 1 c⁻¹ c
  intro T
  have eq (r s : Perm J) : c * r * c⁻¹ = c * s * c⁻¹ ↔ r = s := by simp
  have front : c * T.row 0 * c⁻¹ = 1 ↔ T.row 0 = 1 := by
    simp
  simp only [move, Perm.one_apply, front, eq]

set_option maxHeartbeats 2000000 in
/-- Every derangement on four letters is conjugate to one of the
two rows in the table. Use the nine image lists to check the conjugacy classes. -/
private lemma two_types (d : Perm J) (hd : ∀ i, d i ≠ i) :
    ∃ c : Perm J, d = c * R 0 1 * c⁻¹ ∨ d = c * R 4 1 * c⁻¹ := by
  have test : ∀ n : Fin 9, ∃ i j : J,
      (∀ k, images n ((swap 1 i * swap 2 j) k) = (swap 1 i * swap 2 j) (R 0 1 k)) ∨
      (∀ k, images n ((swap 1 i * swap 2 j) k) = (swap 1 i * swap 2 j) (R 4 1 k)) := by
    decide
  obtain ⟨n,w⟩ := (orders (Equiv.refl J)).surjective ⟨d,hd⟩
  have hw (k : J) : d k = images n k := by
    have h : (orders (Equiv.refl J) n).val = d := congrArg Subtype.val w
    rw [← h]
    exact orders_apply (Equiv.refl J) n k
  obtain ⟨i,j,h⟩ := test n
  simp_rw [← hw] at h
  let c : Perm J := swap 1 i * swap 2 j
  refine ⟨c, ?_⟩
  have conjugate (e : Perm J) (he : ∀ k, d (c k) = c (e k)) : d = c * e * c⁻¹ := by
    rw [← mul_inv_cancel_right d c, show d*c = c*e from Equiv.ext he]
  exact h.imp (conjugate _) (conjugate _)

/-- The two possible integer coefficients are 4 and −2, both equal
to 1 after passing to any field of characteristic three. -/
theorem mass_four {K : Type*} [Field K] [CharP K 3] (d : Perm (Fin 4))
    (hd : ∀ i, d i ≠ i) :
    ((PrimeRota.Latin.mass (fun L : PrimeRota.Latin (Fin 4) =>
      L.row 0 = 1 ∧ L.row 1 = d) : ℤ) : K) * ((Perm.sign d : ℤ) : K) = 1 := by
  change (weight d : K) * ((Perm.sign d : ℤ) : K) = 1
  have three : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have sg (c e : Perm J) : Perm.sign (c * e * c⁻¹) = Perm.sign e := by
    rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign c), mul_inv_cancel_right]
  obtain ⟨c,h|h⟩ := two_types d hd
  · have m : weight (R 0 1) = 4 := by rw [weight_pattern]; decide
    have s : Perm.sign (R 0 1) = 1 := by
      change Perm.sign (swap (0 : J) 2 * swap 1 3) = 1
      simp [Perm.sign_swap (by decide : (0 : J) ≠ 2),
        Perm.sign_swap (by decide : (1 : J) ≠ 3)]
    rw [h, weight_conj, sg, m, s]
    simpa using (show (4 : K) = 1 by rw [show (4 : K) = 3+1 by ring, three, zero_add])
  · have m : weight (R 4 1) = 2 := by rw [weight_pattern]; decide
    have s : Perm.sign (R 4 1) = -1 := by
      change Perm.sign (swap (0 : J) 2 * swap 1 3 * swap 2 3) = -1
      simp [Perm.sign_swap (by decide : (0 : J) ≠ 2),
        Perm.sign_swap (by decide : (1 : J) ≠ 3), Perm.sign_swap (by decide : (2 : J) ≠ 3)]
    rw [h, weight_conj, sg, m, s]
    simpa using (show -(2 : K) = 1 by rw [show -(2 : K) = 1-3 by ring, three, sub_zero])

open ThreeMarks

/-- Reindex the four symbols, columns and rows, choosing the first two
row indices to be the two prescribed rows of the game. -/
theorem mass_four_any {I : Type} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [CharP K 3] (size : Fintype.card I = 4)
    {a b : I} (ab : a ≠ b) (d : Perm I) (hd : ∀ i, d i ≠ i) :
    ((PrimeRota.Latin.mass (fun L : PrimeRota.Latin I =>
      L.row a = 1 ∧ L.row b = d) : ℤ) : K) * ((Perm.sign d : ℤ) : K) = 1 := by
  obtain ⟨f,rfl,rfl⟩ := pick size a b ab
  obtain ⟨e,rfl⟩ := f.permCongr.surjective d
  have he (i : J) : e i ≠ i := by
    intro hi
    exact hd (f i) (by simp [permCongr_apply,hi])
  have equal : mass (fun T : Latin J => T.row 0 = 1 ∧ T.row 1 = e) =
      mass (fun L : Latin I => L.row (f 0) = 1 ∧ L.row (f 1) = f.permCongr e) := by
    unfold mass
    refine Fintype.sum_equiv (changeIndex f) _ _ fun T => ?_
    have sg1 (p : Board J) : sg ℤ (fun i => f.permCongr (p (f.symm i))) = sg ℤ p := by
      simp only [sg,Perm.sign_permCongr]
      exact Equiv.prod_comp f.symm (fun j => (Perm.sign (p j) : ℤ))
    have z : (send f T).score = T.score := by
      simp only [score,send,sg1]
    have one : f.permCongr 1 = 1 := by ext; simp [permCongr_apply]
    have pred : ((send f T).row (f 0) = 1 ∧ (send f T).row (f 1) = f.permCongr e) ↔
        T.row 0 = 1 ∧ T.row 1 = e := by
      have fst : f.permCongr (T.row 0) = 1 ↔ T.row 0 = 1 := by
        rw [← one, f.permCongr.injective.eq_iff]
      simp only [send, f.symm_apply_apply, fst, f.permCongr.injective.eq_iff]
    rw [show changeIndex f T = send f T from rfl]
    simp only [z]
    split_ifs <;> grind
  rw [← equal, Perm.sign_permCongr]
  exact mass_four e he

end Branching.Four
#print axioms Branching.Four.mass_four
#print axioms Branching.Four.mass_four_any
