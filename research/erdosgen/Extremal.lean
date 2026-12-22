import Spine
import Mathlib.Data.Fintype.Card

namespace ErdosGen

-- Two-sided pincer: a bound plus an actual attaining admissible witness.
theorem exact_maximum {α : Type} (admissible : α → Prop) (score : α → ℕ) (K : ℕ)
    (upper : ∀ a, admissible a → score a ≤ K)
    (attains : ∃ a, admissible a ∧ score a = K) :
    (∀ a, admissible a → score a ≤ K) ∧ ∃ a, admissible a ∧ score a = K :=
  ⟨upper, attains⟩

-- A reusable injective shadow (e.g. distinct differences, distinct midpoint
-- incidences, private colors). The cardinality result is not a heuristic.
structure FiniteShadow (A B : Type) where
  map : A → B
  injective : Function.Injective map

def FiniteShadow.then {A B C : Type}
    (f : FiniteShadow A B) (g : FiniteShadow B C) : FiniteShadow A C :=
  ⟨g.map ∘ f.map, g.injective.comp f.injective⟩

theorem FiniteShadow.budget {A B : Type} [Fintype A] [Fintype B]
    (f : FiniteShadow A B) : Fintype.card A ≤ Fintype.card B :=
  Fintype.card_le_of_injective f.map f.injective

-- Concrete normalized finite-obstruction rule: compose the certificate's
-- witness projection with a cardinality bound rather than re-search.
theorem no_large_shadow {A B C : Type} [Fintype A] [Fintype C]
    (f : FiniteShadow A B) (g : FiniteShadow B C)
    (h : Fintype.card C < Fintype.card A) : False :=
  (not_lt_of_ge ((f.then g).budget)) h

#print axioms exact_maximum
#print axioms FiniteShadow.then
#print axioms no_large_shadow
end ErdosGen
