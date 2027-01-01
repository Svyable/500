import ProbeThreshold

/-!
# A seventeen-image experiment on the twelve-square

Rebase the five words at 1365. This changes which disagreements
can be tested by a single cell without changing the line moments.
-/

namespace MomentTomography

private def alt12 (p : Fin 4) : ℕ := [931, 1582, 2233, 2254][p.val]'p.isLt

/-- An alternative origin for the five words in `choices12`. -/
def hard12 : LineChoices 12 (Fin 4) where
  base i := Nat.testBit 1365 i.val
  alt p i := Nat.testBit (alt12 p) i.val
  distinct := by decide +kernel
  injective := by
    have h : ∀ p q : Fin 4, (∀ i : Fin 12,
        (alt12 p).testBit i.val = (alt12 q).testBit i.val) → p = q := by decide +kernel
    exact fun {p q} e => h p q (congrFun e)
  vanish := by unfold ZeroMoments; decide +kernel

end MomentTomography
