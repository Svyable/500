module

@[expose] public section

/-! For each k, all subsets choosing at most one of each pair of size-14 tiles
admit a common integer tiling complement of the same prescribed least period.
These are exactly the compatible subsets, yielding 2^k maximal choices.
The period can vary with k. -/
namespace UnboundedOmegaTwo

abbrev I (k : Nat) := Fin k × Bool

def Tiles (A C : Int → Prop) : Prop :=
  ∀ t, ∃ x, (A x ∧ C (t - x)) ∧ ∀ y, A y → C (t - y) → y = x
def Least (p : Int) (C : Int → Prop) : Prop :=
  ∀ t : Int, (∀ x, C (x + t) ↔ C x) ↔ p ∣ t

/-- Main theorem: for every k : Nat, there is a period P > 0 and a family of 2k distinct
    size-14 integer tiles (ω(14) = 2) whose maximal compatible subfamilies at least period P
    are in exact bijection with (Fin k → Bool), of cardinality 2^k. -/
theorem unbounded_facets (k : Nat) :
    ∃ (p : Int), 0 < p ∧
    ∃ (T : I k → Int → Prop),
      (∀ i, ∃ f : Fin 14 → Int, (∀ a b, f a = f b → a = b) ∧ ∀ x, T i x ↔ ∃ a, x = f a) ∧
      (∀ i j, (∀ x, T i x ↔ T j x) → i = j) ∧
      (let compatible := fun S : I k → Prop =>
         ∃ C, Least p C ∧ ∀ i, S i → Tiles (T i) C
       let maximal := fun S : I k → Prop =>
         compatible S ∧ ∀ U, compatible U → (∀ i, S i → U i) → ∀ i, U i → S i
       (∀ S, compatible S ↔ ∀ j : Fin k, ¬ (S (j, false) ∧ S (j, true))) ∧
       ∃ M : (Fin k → Bool) → (I k → Prop),
         (∀ σ, maximal (M σ)) ∧
         (∀ σ τ, (∀ i, M σ i ↔ M τ i) → σ = τ) ∧
         (∀ S, maximal S → ∃ σ, ∀ i, S i ↔ M σ i)) := by sorry

end UnboundedOmegaTwo
