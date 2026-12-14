import Goldberg
namespace ProofAtlas500.Heilbronn

/-- All triangles joining the replacement to two retained points have
unsigned determinant at least 4 in the 6 by 9 rectangle. -/
def replacementSafe (p : Int × Int) (x y d : Int) : Prop :=
  ∀ a ∈ points, ∀ b ∈ points, a ≠ p → b ≠ p → a ≠ b →
    let v := (a.2-b.2)*x + (b.1-a.1)*y + (a.1*b.2-a.2*b.1)*d
    4*d ≤ v ∨ v ≤ -(4*d)

end ProofAtlas500.Heilbronn
