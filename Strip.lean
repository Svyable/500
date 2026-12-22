module
public import Rectangular

@[expose] public section

namespace Trifference.ThreeBlock.Wide
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

private theorem contact : ∀ x y : Fin 12, x ≠ 0 → y ≠ 0 → x ≠ y → edge x = edge y →
    vertex x = 0 ∨ vertex y = 0 →
    opposite x ≠ opposite y ∧ opposite x ≠ 1 ∧ opposite y ≠ 1 := by decide +kernel

private theorem cells : ∀ x y : Fin 12, vertex x = vertex y → edge x = edge y → x = y := by decide +kernel
variable {k t : ℕ}
private abbrev Index (k t : ℕ) := (Fin (k+1) × Fin 12) ⊕ Fin t
private def row : Index k t → Fin (k+1) × Fin 4
  | .inl (i,x) => (i,vertex x)
  | .inr _ => (0,0)
private def col : Index k t → (Fin (k+1) × Fin 6) ⊕ Fin t
  | .inl (i,x) => .inl (i,edge x)
  | .inr z => .inr z
private def ink : Index k t → Fin 4
  | .inl (_,x) => opposite x
  | .inr _ => 1
private def strip (k t : ℕ) : Finset (Index k t) := univ.erase (.inl (0,0))

private theorem valid (k t : ℕ) :
    Separates (strip k t) row col ink ∧ Faithful (strip k t) row col ink := by
  constructor
  · rintro (⟨i,x⟩|x) hx (⟨j,y⟩|y) hy (⟨l,z⟩|z) hz u v w
    · exact (tetrahedra (k+1)).1 (i,x) (mem_univ _) (j,y) (mem_univ _) (l,z) (mem_univ _)
        (mt (congrArg Sum.inl) u) (mt (congrArg Sum.inl) v) (mt (congrArg Sum.inl) w) |>.imp_right
          (Or.imp_left (by simp [Apart,col]))
    · have p := contact x y
      have same := cells x y
      simp [strip, row,col,ink,Apart] at *
      grind
    · have p := contact x z
      have same := cells x z
      simp [strip, row,col,ink,Apart] at *
      grind
    · simp [col,Apart] at *; grind
    · have p := contact y z
      have same := cells y z
      simp [strip, row,col,ink,Apart] at *
      grind
    all_goals simp [col,Apart] at *; grind
  · rintro (⟨i,x⟩|x) _ (⟨j,y⟩|y) _ u v w
    · exact congrArg Sum.inl ((tetrahedra (k+1)).2.1 (i,x) (mem_univ _) (j,y)
        (mem_univ _) u (Sum.inl.inj v) w)
    all_goals simp [col] at *
    exact v

/-- Exact maximum for every multiple of four rows and every column count
strictly above the tetrahedral ratio. -/
theorem exact_wide (k t : ℕ) (ht : 0 < t) :
    IsGreatest {n : ℕ | ∃
      (a : Fin n → Fin (k+1) × Fin 4)
      (b : Fin n → (Fin (k+1) × Fin 6) ⊕ Fin t)
      (c : Fin n → Fin 4), Separates univ a b c ∧ Faithful univ a b c}
      (12*(k+1) + t - 1) := by
  constructor
  · have size : Fintype.card ↥(strip k t) = 12*(k+1) + t - 1 := by
      rw [Fintype.card_coe, strip, card_erase_of_mem (mem_univ _), card_univ]
      simp [Index,Fintype.card_sum,Fintype.card_prod]
      omega
    let e := (Fintype.equivFinOfCardEq size).symm
    let g := fun i => (e i).val
    have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    obtain ⟨hs,hf⟩ := valid k t
    refine ⟨row ∘ g, col ∘ g, ink ∘ g, ?_, ?_⟩
    · intro x _ y _ z _ u v w
      exact hs _ (e x).property _ (e y).property _ (e z).property
        (mt (@inj x y) u) (mt (@inj x z) v) (mt (@inj y z) w)
    · intro x _ y _ u v w
      exact inj (hf _ (e x).property _ (e y).property u v w)
  · rintro n ⟨a,b,c,h,f⟩
    have cap := long_side h f (by simp [Fintype.card_prod]; omega)
      (by simp [Fintype.card_sum,Fintype.card_prod]; omega)
      (by simp [Fintype.card_sum,Fintype.card_prod]; omega)
    simp only [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at cap
    omega

#print axioms exact_wide
end Trifference.ThreeBlock.Wide
