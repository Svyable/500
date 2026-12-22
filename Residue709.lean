module
public import Mathlib.Data.Nat.ModEq
public import Hall709
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Residue energy of the actual union. Adapted from Chen and Korsky,
Improved Bounds for Distinct Multiples in Intervals, v2, Lemma 2.1. -/
@[expose] public section
namespace Erdos709
open Finset

def triples (D U : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (D ×ˢ U ×ˢ U).filter fun p => 2*p.2.1 ≡ p.2.2 [MOD p.1]

def energy (D U : Finset ℕ) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ U, (D.filter fun d => 2*x ≡ 2*y [MOD d]).card

private def pairs (U : Finset ℕ) (f g : ℕ → ℕ) :=
  (U ×ˢ U).filter fun w => f w.1 = g w.2

private theorem decompose (U : Finset ℕ) (f g : ℕ → ℕ) (Z : Finset ℕ)
    (h : ∀ x ∈ U, f x ∈ Z) :
    (pairs U f g).card = ∑ z ∈ Z,
      (U.filter fun x => f x = z).card * (U.filter fun y => g y = z).card := by
  rw [card_eq_sum_card_fiberwise (s := pairs U f g) (t := Z) (f := fun p => f p.1) ?_]
  · apply sum_congr rfl
    intro z _
    rw [← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [pairs,mem_filter,mem_product]
    grind
  · intro p hp
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1

private theorem cross (U : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x y, g x = g y → f x = f y) :
    (pairs U f g).card ≤ (pairs U f f).card := by
  let Z := U.image f ∪ U.image g
  have hf : ∀ x ∈ U, f x ∈ Z := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ U, g x ∈ Z := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  have small : (pairs U g g).card ≤ (pairs U f f).card := by
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h _ _ (mem_filter.mp hp).2⟩
  have cs : 2 * (pairs U f g).card ≤ (pairs U f f).card + (pairs U g g).card := by
    rw [decompose U f g Z hf,decompose U f f Z hf,decompose U g g Z hg,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have am (a b : ℕ) : 2 * (a*b) ≤ a*a + b*b := by
      rcases le_total a b with le | le
      · nlinarith [Nat.mul_le_mul_left (b-a) le, Nat.sub_add_cancel le]
      · nlinarith [Nat.mul_le_mul_left (a-b) le, Nat.sub_add_cancel le]
    exact am _ _
  omega

theorem triples_le (D U : Finset ℕ) : (triples D U).card ≤ energy D U := by
  have eq : (triples D U).card = ∑ d ∈ D,
      (pairs U (fun x => 2*x % d) (fun y => y % d)).card := by
    simp only [triples,card_filter,sum_product,pairs]
    rfl
  rw [eq]
  refine (sum_le_sum (s := D) (fun d _ => cross U (fun x => 2*x % d)
    (fun x => x % d) (fun x y h => Nat.ModEq.mul_left 2 (show x ≡ y [MOD d] from h)))).trans ?_
  unfold energy
  simp only [pairs, card_filter, sum_product]
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  rfl

theorem energy_le {D U : Finset ℕ} {B : ℕ}
    (off : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (D.filter fun d => 2*x ≡ 2*y [MOD d]).card ≤ B) :
    energy D U ≤ U.card * (D.card + U.card * B) := by
  unfold energy
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ y ∈ U, ((if x = y then D.card else 0) + B) := by
      apply sum_le_sum
      intro y hy
      split
      · exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
      · simpa using off x hx y hy (by assumption)
    _ = _ := by simp [sum_add_distrib,hx]
end Erdos709
