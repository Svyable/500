import FourOrders
import CoupleWeight
import MassFour

/-! Evaluate the signed score in rank four by grouping Latin squares
according to the symbol permutation directly below the identity row. -/
namespace Branching.Four
open ThreeMarks PrimeRota PrimeRota.Two Equiv Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

private lemma regroup (a b : I) (w : Perm I → K) :
    (∑ L : Latin I, if L.row a = 1 then (L.score : K) * w (L.row b) else 0) =
    ∑ d : Perm I, (Latin.mass (fun L : Latin I => L.row a = 1 ∧ L.row b = d) : K) * w d := by
  simp only [Latin.mass, Int.cast_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (Perm I)))]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : L.row a = 1 <;> simp [h]

private lemma fixed_mass {a b : I} (ab : a ≠ b) (d : Perm I) (i : I) (hi : d i = i) :
    Latin.mass (fun L : Latin I => L.row a = 1 ∧ L.row b = d) = 0 := by
  unfold Latin.mass
  apply sum_eq_zero
  intro L _
  apply ite_eq_right
  rintro ⟨ha,hb⟩
  apply (L.col i).injective.ne ab
  rw [← L.agree,← L.agree,ha,hb,hi,Perm.one_apply]

variable [CharP K 3]

/-- The first placement is the identity. In characteristic three every
derangement has unsigned coefficient one in the second-placement score. -/
theorem derangement_score (size : Fintype.card I = 4) {a b : I} (ab : a ≠ b)
    (B : Matrix I I K) (r : Perm I) :
    placed (couple a b 1 B r) =
      ((Perm.sign r : ℤ) : K) * ∑ d : derangements I, ∏ i, B (r i) (d.val i) := by
  rw [couple_weight ab]
  simp only [mul_assoc]
  rw [regroup a b (fun d => ((Perm.sign d : ℤ) : K) * ∏ i, B (r i) (d i))]
  congr 1
  symm
  refine Fintype.sum_of_injective (fun d : derangements I => d.val)
    Subtype.val_injective _ _ ?_ ?_
  · intro d miss
    have fixed : ¬ ∀ i, d i ≠ i := fun h => miss ⟨⟨d,h⟩,rfl⟩
    push Not at fixed
    obtain ⟨i,e⟩ := fixed
    rw [fixed_mass ab d i e,Int.cast_zero,zero_mul]
  · intro d
    rw [← mul_assoc,mass_four_any (K := K) size ab d.val d.property,one_mul]

local notation "J" => Fin 4

/-- Reindex the product and its nine terms by a freely chosen slot frame. -/
theorem framed_score (u : J ≃ I) {a b : I} (ab : a ≠ b)
    (B : Matrix I I K) (r : Perm I) :
    placed (couple a b 1 B r) =
      ((Perm.sign r : ℤ) : K) * ∑ n : Fin 9, ∏ i : J, B (r (u i)) (u (images n i)) := by
  have size : Fintype.card I = 4 := by rw [← Fintype.card_congr u,Fintype.card_fin]
  rw [derangement_score size ab]
  congr 1
  symm
  refine Fintype.sum_equiv (orders u) _ _ fun n => ?_
  refine Fintype.prod_equiv u _ _ fun i => ?_
  rw [orders_apply]

end Branching.Four
#print axioms Branching.Four.derangement_score
#print axioms Branching.Four.framed_score
