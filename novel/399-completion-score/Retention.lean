module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
Exact thinning identities with all denominators cleared. The labels of a
configuration may be ordered. Only the support needs to have fixed cardinality.
-/

namespace Trifference
open Finset
variable {α : Type} [DecidableEq α]

/-- Mass of a retained subset, with keep and discard weights a and b. -/
def mass (S : Finset α) (a b : ℕ) (R : Finset α) : ℕ :=
  a ^ R.card * b ^ (S \ R).card

theorem mass_sum (S : Finset α) (a b : ℕ) :
    ∑ R ∈ S.powerset, mass S a b R = (a+b)^S.card := by
  simpa only [mass, prod_const] using
    (prod_add (fun _ : α => a) (fun _ => b) S).symm

theorem forced_mass {S A : Finset α} (hA : A ⊆ S) (a b : ℕ) :
    (a+b)^A.card * (∑ R ∈ S.powerset, if A ⊆ R then mass S a b R else 0) =
      (a+b)^S.card * a^A.card := by
  let f := fun x : α => if x ∈ A then 0 else b
  have tot : (∑ R ∈ S.powerset, if A ⊆ R then mass S a b R else 0) =
      ∏ x ∈ S, (a + f x) := by
    rw [prod_add (fun _ : α => a) f S]
    refine sum_congr rfl ?_
    intro R _
    rw [prod_const]
    by_cases har : A ⊆ R
    · rw [ite_eq_left har]
      have hprod : (∏ x ∈ S \ R, f x) = b ^ (S \ R).card := by
        rw [← prod_const]
        refine prod_congr rfl ?_
        intro i hi
        exact ite_eq_right fun h => (mem_sdiff.mp hi).2 (har h)
      rw [hprod]
      rfl
    · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp har
      rw [ite_eq_right har, prod_eq_zero (mem_sdiff.mpr ⟨hA hi,hn⟩) (show f i = 0 from ite_eq_left hi),
        mul_zero]
  have hin : (∏ x ∈ A, (a + f x)) = a^A.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,hi]
  have hout : (∏ x ∈ S \ A, (a + f x)) = (a+b)^(S \ A).card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
  rw [tot, ← prod_sdiff hA, hin, hout, ← mul_assoc, ← pow_add,
    Nat.add_comm A.card, card_sdiff_add_card_eq_card hA]

theorem configuration_mass {β : Type} (S : Finset α) (E : Finset β)
    (supp : β → Finset α) (k a b : ℕ)
    (hs : ∀ x ∈ E, supp x ⊆ S) (hk : ∀ x ∈ E, (supp x).card = k) :
    (a+b)^k * (∑ R ∈ S.powerset, mass S a b R * (E.filter (fun x => supp x ⊆ R)).card)
      = (a+b)^S.card * (a^k * E.card) := by
  have each (R : Finset α) :
      mass S a b R * (E.filter (fun x => supp x ⊆ R)).card =
      ∑ x ∈ E, if supp x ⊆ R then mass S a b R else 0 := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _x ∈ E, (a+b)^S.card * a^k := by
      refine sum_congr rfl fun x hx => ?_
      simpa only [hk x hx] using forced_mass (hs x hx) a b
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm, mul_assoc]

end Trifference
