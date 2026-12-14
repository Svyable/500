import Goldberg
namespace ProofAtlas500.Heilbronn

def nineSafe (p q : Int × Int) (x y d : Int) : Prop :=
  ∀ a ∈ points, ∀ b ∈ points, a ≠ p → b ≠ p → a ≠ q → b ≠ q → a ≠ b →
    let v := (a.2-b.2)*x + (b.1-a.1)*y + (a.1*b.2-a.2*b.1)*d
    4*d ≤ v ∨ v ≤ -(4*d)

def joint (p q : Int × Int) (x y u v d : Int) : Prop :=
  ∀ a ∈ points, a ≠ p → a ≠ q →
    let z := (u-x)*(a.2*d-y) - (v-y)*(a.1*d-x)
    4*d*d ≤ z ∨ z ≤ -(4*d*d)

end ProofAtlas500.Heilbronn
