import Replace
import ShiftedSmall

/-! # Where the shifted lonely runner statement fails, in Lean

For `5 ≤ n ≤ 28` the kernel checks an explicit certificate. For `n ≥ 95` the
replacement rule of `Replace.lean` gives the cover. The range `29 ≤ n ≤ 94`
is not covered here. The positive cases `n ≤ 4` are theorems in the literature
(Cslovjecsek, Malikiosis, Naszódi and Schymura for `n = 3`; Alcántara, Criado
and Santos for `n = 4`) and are not formalized here. -/

namespace Runner.Shifted

open Cert in
/-- Arbitrary starting phases break the lonely runner bound `1/(n+1)` for
`5 ≤ n ≤ 28` and for every `n ≥ 95`. -/
theorem shifted_fails (n : ℕ) (hn : (5 ≤ n ∧ n ≤ 28) ∨ 95 ≤ n) : ¬ ShiftedLonely n := by
  rcases hn with ⟨h5, h28⟩ | h
  · interval_cases n
    exacts [refute5, refute6, refute7, refute8, refute9, refute10, refute11, refute12, refute13, refute14, refute15, refute16, refute17, refute18, refute19, refute20, refute21, refute22, refute23, refute24, refute25, refute26, refute27, refute28]
  · exact large n h

end Runner.Shifted
