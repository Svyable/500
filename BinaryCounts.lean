module

public import Enhanced

@[expose] public section
/-! Multiplicity matching in a two-valued row and the opposite column. -/
namespace Branching
open Finset Equiv
open scoped Classical

/-- In a two-valued row, a column with no free label has the opposite
multiplicities after deleting the marked entry. The field identity determines
the integer count because the expected count lies strictly between 0 and p. -/
lemma binary_counts {m p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [CharP K p]
    (hm : 3 ≤ m) (size : Fintype.card I = 2*m) (shape : p+1 = 2*m)
    (D : I → I → K) (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1)
    (x i : I) (u v : K) (uv : u ≠ v)
    (bin : ∀ j, D x j = u ∨ D x j = v)
    (cv : ((univ.erase i).filter fun j => D x j ≠ u).card = m+1)
    (narrow : ∀ y, x ≠ y → u + D y i = 0 ∨ v + D y i = 0) :
    ((univ.erase x).filter fun y => u + D y i = 0).card = m+1 := by
  let G := (univ.erase i).filter fun j => D x j ≠ u
  let T := (univ.erase x).filter fun y => u + D y i = 0
  change G.card = m+1 at cv
  change T.card = m+1
  have c : (univ.erase x).card = p := by
    rw [card_erase_of_mem (mem_univ _), card_univ, size]
    omega
  have ci : (univ.erase i).card = p := by
    rw [card_erase_of_mem (mem_univ _), card_univ, size]
    omega
  have r : (↑(m+1 : ℕ) : K) * (v-u) = 1-D x i := by
    calc
      _ = ∑ _j ∈ G, (v-u) := by rw [sum_const, nsmul_eq_mul, cv]
      _ = ∑ j ∈ G, (D x j - u) := by
        refine sum_congr rfl fun j hj => ?_
        rw [(bin j).resolve_left (mem_filter.mp hj).2]
      _ = ∑ j ∈ univ.erase i, (D x j - u) := by
        refine sum_subset (filter_subset _ _) fun j hj out => ?_
        apply sub_eq_zero.mpr
        by_contra ne
        exact out (mem_filter.mpr ⟨hj, ne⟩)
      _ = 1-D x i := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ci, CharP.cast_eq_zero K p,
          zero_mul, sub_zero]
        apply eq_sub_of_add_eq
        rw [sum_erase_add _ (D x) (mem_univ i), row]
  have s : (T.card : K) * (v-u) = 1-D x i := by
    calc
      _ = ∑ _y ∈ T, (v-u) := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ y ∈ T, (D y i + v) := by
        refine sum_congr rfl fun y hy => ?_
        rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (mem_filter.mp hy).2, add_comm]
      _ = ∑ y ∈ univ.erase x, (D y i + v) := by
        refine sum_subset (filter_subset _ _) fun y hy out => ?_
        rw [add_comm]
        exact (narrow y (mem_erase.mp hy).1.symm).resolve_left
          (fun e => out (mem_filter.mpr ⟨hy, e⟩))
      _ = 1-D x i := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, c, CharP.cast_eq_zero K p,
          zero_mul, add_zero]
        apply eq_sub_of_add_eq
        rw [sum_erase_add _ (fun y => D y i) (mem_univ x), col]
  have cast : (T.card : K) = ↑(m+1 : ℕ) :=
    mul_right_cancel₀ (sub_ne_zero.mpr uv.symm) (s.trans r.symm)
  have bound : T.card ≤ p := by
    rw [← c]
    exact card_le_card (filter_subset _ _)
  rcases lt_trichotomy T.card (m+1) with h | h | h
  · have z : (↑(m+1-T.card : ℕ) : K) = 0 := by rw [Nat.cast_sub h.le, cast, sub_self]
    have d := (CharP.cast_eq_zero_iff K p _).mp z
    have := Nat.le_of_dvd (by omega : 0 < m+1-T.card) d
    omega
  · exact h
  · have z : (↑(T.card-(m+1) : ℕ) : K) = 0 := by rw [Nat.cast_sub h.le, cast, sub_self]
    have d := (CharP.cast_eq_zero_iff K p _).mp z
    have := Nat.le_of_dvd (by omega : 0 < T.card-(m+1)) d
    omega

end Branching
