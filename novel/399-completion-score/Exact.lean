module
public import Density
@[expose] public section
namespace Trifference
open Finset

theorem word_count (m : ℕ) : (univ : Finset (Word m)).card = 9^m := by
  unfold Word
  rw [card_univ, Fintype.card_pi_const, show Fintype.card Label = 9 by decide]

/-- Exact ordered obstruction count, with all three diagonals removed. -/
theorem exact_product (m : ℕ) :
    (triples (univ : Finset (Word m)) off).card + 3*81^m = 225^m + 2*9^m := by
  let U : Finset (Word m) := univ
  let T := triples U off
  let A := (U ×ˢ U).image fun p => (p.1,p.1,p.2)
  let B := (U ×ˢ U).image fun p => (p.1,p.2,p.1)
  let C := (U ×ˢ U).image fun p => (p.1,p.2,p.2)
  let D := U.image fun x => (x,x,x)
  let L := (U ×ˢ (U ×ˢ U)).filter fun t => ∀ i, ¬sep (t.1 i) (t.2.1 i) (t.2.2 i)
  have eqL : L = T ∪ ((A ∪ B) ∪ C) := by
    ext ⟨x,y,z⟩
    simp [L,T,triples,off,U,A,B,C,sep]
    grind
  have ab : A ∩ B = D := by
    ext ⟨x,y,z⟩
    simp [A,B,D,U]
    grind
  have abc : (A ∪ B) ∩ C = D := by
    ext ⟨x,y,z⟩
    simp [A,B,C,D,U]
    grind
  have dis : T ∩ ((A ∪ B) ∪ C) = ∅ := by
    ext ⟨x,y,z⟩
    simp [T,triples,off,A,B,C,U,sep]
    grind
  have sq : (U ×ˢ U).card = 81^m := by
    rw [card_product, word_count, ← mul_pow, show (9 : ℕ)*9 = 81 by decide]
  have ca : A.card = 81^m := by
    unfold A
    rw [card_image_of_injective _ (by intro x y; simp), sq]
  have cb : B.card = 81^m := by
    unfold B
    rw [card_image_of_injective _ (by intro x y; simp; grind), sq]
  have cc : C.card = 81^m := by
    unfold C
    rw [card_image_of_injective _ (by intro x y; simp; grind), sq]
  have cd : D.card = 9^m := by
    unfold D
    rw [card_image_of_injective _ (by intro x y; simp), word_count]
  let f : ↥L → Fin m → Column := fun t i =>
    ⟨(t.val.1 i,t.val.2.1 i,t.val.2.2 i), (mem_filter.mp t.property).2 i⟩
  let g : (Fin m → Column) → ↥L := fun t =>
    ⟨(fun i => (t i).val.1, fun i => (t i).val.2.1, fun i => (t i).val.2.2),
      mem_filter.mpr ⟨by simp [U], fun i => (t i).property⟩⟩
  have cl := Fintype.card_congr (show ↥L ≃ (Fin m → Column) from
    ⟨f,g,fun _ => rfl,fun _ => rfl⟩)
  rw [Fintype.card_pi_const, column_count, Fintype.card_coe, eqL] at cl
  have i := card_union_add_card_inter A B
  have j := card_union_add_card_inter (A ∪ B) C
  have k := card_union_add_card_inter T ((A ∪ B) ∪ C)
  rw [ab] at i
  rw [abc] at j
  rw [dis,card_empty] at k
  change T.card + 3*81^m = _
  omega

/-- Keep probability 25/5^m. For m = 2 the entire product is kept. -/
theorem density_corrected (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      2503622425 * (25^m * 9^m) + 1248828125 * (3*81^m - 2*9^m)
        ≤ 2000000000 * 125^m * C.card := by
  classical
  let A := (univ : Finset (Codeword m)).powerset.filter trifferent
  have ne : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [trifferent]⟩⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image A Finset.card ne
  refine ⟨C, (mem_filter.mp hC).2, ?_⟩
  have cap : ∀ D : Finset (Codeword m), trifferent D → D.card ≤ C.card :=
    fun D hD => hmax D (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hD⟩)
  have hp : 25 ≤ 5^m := Nat.pow_le_pow_right (by decide : 0 < 5) hm
  have d : 25 + (5^m - 25) = 5^m := by omega
  have h := density_thin (univ : Finset (Word m)) 25 (5^m - 25) C.card (by omega) cap
  rw [d, word_count] at h
  have h' : 3752450550 * 225^m ≤ 2000000000 * 125^m * C.card +
      1248828125 * (triples (univ : Finset (Word m)) off).card := by
    calc
      _ = 150098022 * ((5^m)^2 * (25 * 9^m)) := by
        rw [← pow_mul, Nat.mul_comm m 2, pow_mul,
          show (225 : ℕ)^m = (5^2)^m * 9^m by rw [← mul_pow,show (5 : ℕ)^2*9 = 225 by decide]]
        ring
      _ ≤ _ := h
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm m 3, pow_mul, show (5 : ℕ)^3 = 125 by decide]
        ring
  have h₀ := exact_product m
  have lo := Nat.pow_le_pow_left (by decide : 9 ≤ 81) m
  rw [← mul_pow, show (25 : ℕ)*9 = 225 by decide]
  omega

theorem density_product (m : ℕ) (hm : 0 < m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      100144897 * 9^m ≤ 80000000 * 5^m * C.card := by
  by_cases small : m = 1
  · subst m
    obtain ⟨C,hC,h⟩ := delete (univ : Finset (Word 1)) off
    have noPairs : pairs (univ : Finset (Word 1)) off = ∅ := by simp [pairs,off]
    rw [word_count, noPairs, card_empty] at h
    have h₀ := exact_product 1
    simp only [pow_one] at *
    exact ⟨C,hC,by omega⟩
  obtain ⟨C,hC,h⟩ := density_corrected m (by omega)
  refine ⟨C,hC,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 25 * 25^m from
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have aux := le_trans (Nat.le_add_right _ _) h
  calc
    _ = 2503622425 * (25^m * 9^m) := by ring
    _ ≤ _ := aux
    _ = _ := by
      rw [show (125 : ℕ)^m = 25^m * 5^m by rw [← mul_pow, show (25 : ℕ)*5 = 125 by decide]]
      ring

end Trifference
