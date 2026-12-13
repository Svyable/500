import Basis

namespace ThreeMarks
open Matrix Finset Module
variable {K : Type*} [Field K]

private lemma unit_eval (u v : Triple) :
    eval3 (K := K) (fun _ => 1) u v = if u = v then 1 else 0 := by
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨a,b,c⟩
  simp [eval3, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

set_option maxHeartbeats 1500000 in
theorem signed_six :
    placed (I := D) (K := K) (fun _ _ => 1) = 199065600 := by
  have e : (fun (_ _ : D) => (1 : M K)) = mark (fun _ => 1) := by
    funext i j
    simp [mark]
  rw [e, contract count]
  simp only [unit_eval, ite_true, mul_one, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sum_boole]
  have h1 : #{u : Triple | u = (u.2.1,u.1,u.2.2)} = 36 := by decide +kernel
  have h2 : #{u : Triple | u = (u.1,u.2.2,u.2.1)} = 36 := by decide +kernel
  have h3 : #{u : Triple | u = (u.2.2,u.2.1,u.1)} = 36 := by decide +kernel
  have h4 : #{u : Triple | u = (u.2.1,u.2.2,u.1)} = 6 := by decide +kernel
  have h5 : #{u : Triple | u = (u.2.2,u.1,u.2.1)} = 6 := by decide +kernel
  rw [h1,h2,h3,h4,h5]
  push_cast
  ring

theorem away_two_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : D → M K) (hb : ∀ i, (B i).det ≠ 0) :
    ∃ p : Board D, ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0 := by
  by_cases h5 : (5:K) = 0
  · let : CharP K 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa)
    exact rota B hb
  refine extract B (fun _ _ => 1) (fun i j a => Or.inl (by rw [mul_one]))
    (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hb i) ?_)
  rw [signed_six, show (199065600:K) = 2^15 * 3^5 * 5^2 by ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ h5)

variable {V : Type*} [AddCommGroup V] [Module K V]
theorem away_basis (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : D → Basis D K V) :
    ∃ p : Board D, ∃ c : D → Basis D K V, ∀ j i, c j i = b i (p i j) := by
  let e := (b 0).equivFun
  let B : D → M K := fun i => Matrix.of fun r x => e (b i r) x
  have hb (i : D) : (B i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact (b i).linearIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨p,hp⟩ := away_two_three h2 h3 B hb
  have li (j : D) : LinearIndependent K (fun i => b i (p i j)) := by
    have h := Matrix.linearIndependent_cols_of_det_ne_zero (hp j)
    change LinearIndependent K (fun i => e (b i (p i j))) at h
    have g := h.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using g
  have size : Fintype.card D = finrank K V := (finrank_eq_card_basis (b 0)).symm
  refine ⟨p, fun j => Basis.mk (li j) ((li j).span_eq_top_of_card_eq_finrank size).ge, ?_⟩
  intro j i
  exact Basis.mk_apply _ _ _

end ThreeMarks
#print axioms ThreeMarks.away_basis
