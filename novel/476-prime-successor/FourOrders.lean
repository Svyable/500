import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! The nine possible second symbol rows, transported to any set of four slots. -/
namespace Branching.Four
open Equiv Finset
local notation "J" => Fin 4

/-- Each row lists four images, in slot order. -/
def images : Fin 9 → J → J :=
  ![![1,0,3,2], ![1,2,3,0], ![1,3,0,2],
    ![2,3,1,0], ![2,0,3,1], ![2,3,0,1],
    ![3,0,1,2], ![3,2,1,0], ![3,2,0,1]]

private theorem unique_image : ∀ n i j, images n i = images n j → i = j := by decide

noncomputable def order (n : Fin 9) : Perm J :=
  Equiv.ofBijective (images n)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {i j} => unique_image n i j, rfl⟩)

theorem moves : ∀ n i, order n i ≠ i := by
  change ∀ n i, images n i ≠ i
  decide

theorem order_inj : Function.Injective order := by
  have test : ∀ n m, (∀ i, images n i = images m i) → n = m := by decide
  exact fun n m h => test n m (fun i => DFunLike.congr_fun h i)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Enumerate the derangements without unfolding any permutation group sum. -/
noncomputable def orders (u : J ≃ I) : Fin 9 ≃ derangements I := by
  let f : Fin 9 → derangements I := fun n => ⟨u.permCongr (order n), by
    intro i
    obtain ⟨j,rfl⟩ := u.surjective i
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,ne_eq, u.injective.eq_iff]
      using moves n j⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro n m h
    exact order_inj (u.permCongr.injective (congrArg (fun z : derangements I => z.val) h))
  rw [card_derangements_eq_numDerangements,← Fintype.card_congr u, Fintype.card_fin,
    Fintype.card_fin]
  decide

theorem orders_apply (u : J ≃ I) (n : Fin 9) (i : J) :
    (orders u n).val (u i) = u (images n i) := by
  change u.permCongr (order n) (u i) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

end Branching.Four
#print axioms Branching.Four.orders_apply
