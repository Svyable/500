module

public import Latin

@[expose] public section

namespace PrimeRota
open Equiv Finset Latin
open scoped Classical

section Marginals
variable {I : Type} [Fintype I] [DecidableEq I]

lemma total1 (a b : I) (_ab : a ≠ b) (f : I → ℤ)
    (e : ∀ k, k ≠ a → f k = f b) :
    ∑ k, f k = f a + (Fintype.card I - 1 : ℤ) * f b := by
  have u (i : I) : f i = f b + if i = a then f a - f b else 0 := by
    by_cases h : i = a
    · rw [h, ite_eq_left rfl]; ring
    · rw [e i h, ite_eq_right h, add_zero]
  conv_lhs => arg 2; ext i; rw [u]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_ite_eq', mem_univ, ite_true]
  ring

lemma total2 (a b c : I) (ab : a ≠ b) (f : I → ℤ)
    (e : ∀ k, k ≠ a → k ≠ b → f k = f c) :
    ∑ k, f k = f a + f b + (Fintype.card I - 2 : ℤ) * f c := by
  have u (i : I) : f i = f c + (if i = a then f a - f c else 0) +
      (if i = b then f b - f c else 0) := by
    by_cases h : i = a
    · rw [h, ite_eq_left rfl, ite_eq_right ab]; ring
    by_cases k : i = b
    · rw [k, ite_eq_right ab.symm, ite_eq_left rfl]; ring
    rw [e i h k, ite_eq_right h, ite_eq_right k, add_zero, add_zero]
  conv_lhs => arg 2; ext i; rw [u]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_ite_eq', mem_univ, ite_true]
  ring

lemma slot (he : Even (Fintype.card I)) (P : Latin I → Prop)
    (a b x : I)
    (hold : ∀ (k : I), k ≠ a → ∀ L, P L ↔ P (L.move 1 (swap b k) 1)) :
    ∀ k, k ≠ a →
      mass (fun L => P L ∧ L.row b k = x) = mass (fun L => P L ∧ L.row b b = x) := by
  intro k ka
  apply mass_equiv he 1 (swap b k) 1
  intro L
  rw [hold k ka L]
  simp [move]

lemma locations (P : Latin I → Prop) (b x : I) :
    mass P = ∑ k, mass (fun L => P L ∧ L.row b k = x) := by
  rw [marginal P (fun L => (L.row b).symm x)]
  apply sum_congr rfl
  intro k _
  congr 1
  funext L
  exact propext (and_congr_right fun _ => by rw [Equiv.symm_apply_eq, eq_comm])

lemma impossible (P : Latin I → Prop) (h : ∀ L, ¬ P L) : mass P = 0 := by
  simp [mass,h]

omit [Fintype I] [DecidableEq I] in
lemma col_distinct (L : Latin I) (a b x : I) (ab : a ≠ b) (ha : L.row a a = x) :
    L.row b a ≠ x := fun e => ab ((L.col a).injective (by rw [← L.agree, ← L.agree,ha,e]))

noncomputable def two (a b x y : I) :=
  mass (fun L : Latin I => L.row a a = x ∧ L.row b b = y)

noncomputable def three (a b c x y z : I) :=
  mass (fun L : Latin I => (L.row a a = x ∧ L.row b b = y) ∧ L.row c c = z)

lemma three_ac (a b c x y z : I) :
    three a b c x y z = three a c b x z y := by
  unfold three
  congr 1
  funext L
  simp only [and_assoc, and_left_comm, and_comm]

lemma three_bca (a b c x y z : I) :
    three a b c x y z = three b c a y z x := by
  unfold three
  congr 1
  funext L
  rw [and_assoc,and_comm]

end Marginals
end PrimeRota
