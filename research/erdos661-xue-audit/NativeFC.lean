/-
Independent reproduction wrapper only.
The formalized refutation is by longjia Xue (@Long-jia-x), Goldbach commit
8903271b625a0c6b0948152ea37248092a29ea9c. The mathematical development uses
Liam Price's P89 work and credits the other sources in Hexagon 2612.12616v1.
This wrapper is not a new proof or a Palomar submission.
-/
module

public import FormalConjectures.ErdosProblems.«661»
public import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb

/-! # Actual native Formal Conjectures statement comparison -/

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Xue661Audit

/-- Direct definition comparison, not a mathematical approximation or implication. -/
theorem minimum_matches (n : ℕ) :
    Erdos661.minimalCrossDistances ℝ² n = Cross661.minimum n := by
  rfl

/-- The released donor entry refutes the precise current FC main predicate.
We never use the FC theorem placeholder itself. -/
theorem native_main_negative :
    ¬ ((fun n => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt)) := by
  exact Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb

/-- Compare through the donor's named minimum and benchmark independently of its
unfolded entry wrapper. -/
theorem native_via_donor_minimum :
    ¬ ((fun n => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt)) := by
  simpa only [Cross661.Small, Cross661.bench, ← minimum_matches] using Erdos89.refute_661

end Xue661Audit
