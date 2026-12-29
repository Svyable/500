/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4ReachComplete
@[expose] public section
namespace C9Loss4

/-- Adding numeric graph edges preserves every bounded padded walk. -/
theorem RowWithin.mono {g G : Graph} {u v k : Nat}
    (hrow : ∀ i j, (g.getD i 0).testBit j=true →
      (G.getD i 0).testBit j=true)
    (h : RowWithin g u k v) : RowWithin G u k v := by
  induction h with
  | zero => exact RowWithin.zero
  | stay _ ih => exact RowWithin.stay ih
  | edge _ he ih => exact RowWithin.edge ih (hrow _ _ he)

/-- Every positive bounded reachability bit remains positive in an
optimistic supergraph that contains every possible actual edge. -/
theorem near_mono (g G : Graph) (u v k : Nat)
    (hrow : ∀ i j, (g.getD i 0).testBit j=true →
      (G.getD i 0).testBit j=true)
    (h : near g u v k=true) : near G u v k=true :=
  near_complete G u v k ((near_sound g u v k h).mono hrow)

/-- Sound early rejection certificate: if even the optimistic supergraph
has no bounded route, neither does any actual completion contained in it. -/
theorem near_false_of_supergraph (g G : Graph) (u v k : Nat)
    (hrow : ∀ i j, (g.getD i 0).testBit j=true →
      (G.getD i 0).testBit j=true)
    (h : near G u v k=false) : near g u v k=false := by
  cases hsub : near g u v k with
  | false => rfl
  | true =>
    have he := near_mono g G u v k hrow hsub
    rw [h] at he
    contradiction

#print axioms RowWithin.mono
#print axioms near_mono
#print axioms near_false_of_supergraph
end C9Loss4
