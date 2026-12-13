module

public import Fixed

@[expose] public section

namespace PrimeRota
open Equiv Finset Latin
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "I" => Option (ZMod p)

lemma normalize (h : 2 < p) :
    mass (fun L : Latin I => L.row none none = none) =
      (Nat.factorial p : ℤ)^2 * redSum p := by
  let P := fun L : Latin I => L.row none none = none
  let f := fun L : Latin I => (removeNone (L.row none),removeNone (L.col none))
  have value (z : Perm F × Perm F) :
      mass (fun L => P L ∧ f L = z) = redSum p := by
    symm
    refine mass_equiv (even_size h) z.2.optionCongr z.1.optionCongr 1 ?_
    intro L
    rcases z with ⟨s,t⟩
    have lift (u : Perm I) (a : Perm F) (hu : u none = none) :
        removeNone (u * a.optionCongr) = a ↔ u = 1 := by
      rw [← Equiv.optionCongr_injective.eq_iff, map_equiv_removeNone]
      simp [hu, show Equiv.refl I = (1 : Perm I) from rfl]
    have col : L.col none none = L.row none none := (L.agree _ _).symm
    simp only [P,f,reduced,move,optionCongr_apply,Option.map_none,one_mul,Perm.mul_apply,
      Prod.mk.injEq]
    by_cases e : L.row none none = none
    · rw [lift _ _ e,lift _ _ (col.trans e)]
      simp [e]
    · exact iff_of_false (fun q => e (by rw [q.1]; rfl)) (fun q => e q.1)
  rw [marginal P f]
  simp only [value,sum_const,card_univ,Fintype.card_prod,Fintype.card_perm,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul,sq]

end PrimeRota
