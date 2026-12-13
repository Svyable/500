import Completion

/-!
Integer second-moment bound for shared failed primality tests.
The double sum below includes its diagonal and both orders of a pair.
-/
namespace PrimePatterns.Incidence
open Finset

def loadAt (S : Finset ℕ) (F : ℕ → Finset ℕ) (a : ℕ) :=
  (S.filter (fun p => a ∈ F p)).card

private theorem exchange (M S : Finset ℕ) (F : ℕ → Finset ℕ) (g : ℕ → ℕ) :
    (∑ a ∈ M, loadAt S F a * g a) =
      ∑ p ∈ S, ∑ a ∈ M.filter (fun a => a ∈ F p), g a := by
  have h (a : ℕ) : loadAt S F a * g a = ∑ p ∈ S, if a ∈ F p then g a else 0 := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, loadAt]
  simp only [h, sum_filter]
  exact sum_comm

private theorem pointwise (j : ℕ) : j * 5 ≤ 6 + j * j := by
  by_cases h : 3 ≤ j
  · have ht := Nat.mul_le_mul_right (j-3) (show 2 ≤ j by omega)
    rw [Nat.mul_sub j j 3] at ht
    have hsq : j * 3 ≤ j * j := Nat.mul_le_mul_left j h
    omega
  have ht : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ht with rfl | rfl | rfl <;> decide

/-- All sets F p lie inside a single budget M. A point of multiplicity
two or three gives equality in the pointwise estimate. -/
theorem moment (M S : Finset ℕ) (F : ℕ → Finset ℕ) (h : ∀ p ∈ S, F p ⊆ M) :
    (∑ p ∈ S, (F p).card) * 5 ≤ M.card * 6 +
      ∑ p ∈ S, ∑ q ∈ S, (F p ∩ F q).card := by
  have hf (p : ℕ) (hp : p ∈ S) : M.filter (fun a => a ∈ F p) = F p := by
    ext a
    exact ⟨fun ha => (mem_filter.mp ha).2, fun ha => mem_filter.mpr ⟨h p hp ha, ha⟩⟩
  have first : (∑ a ∈ M, loadAt S F a * 5) = (∑ p ∈ S, (F p).card) * 5 := by
    rw [exchange M S F (fun _ => 5)]
    have aux (T : Finset ℕ) : (∑ p ∈ T, (F p).card * 5) = (∑ p ∈ T, (F p).card) * 5 := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hp ih => rw [sum_insert hp, sum_insert hp, ih, Nat.add_mul]
    rw [← aux]
    apply sum_congr rfl
    intro p hp
    rw [hf _ hp, sum_const, Nat.nsmul_eq_mul]
  have second : (∑ a ∈ M, loadAt S F a * loadAt S F a) =
      ∑ p ∈ S, ∑ q ∈ S, (F p ∩ F q).card := by
    rw [exchange M S F (loadAt S F)]
    apply sum_congr rfl
    intro p hp
    rw [hf _ hp]
    have aux := exchange (F p) S F (fun _ => 1)
    simp only [Nat.mul_one, sum_const, Nat.nsmul_eq_mul] at aux
    rw [aux]
    apply sum_congr rfl
    intro q _
    exact congrArg Finset.card (by ext a; simp only [mem_filter, mem_inter])
  have hh := sum_le_sum (s := M) (fun a _ => pointwise (loadAt S F a))
  rw [first, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, second] at hh
  exact hh

end PrimePatterns.Incidence
