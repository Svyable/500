/-
Independent reproduction wrapper only.
The formalized refutation is by longjia Xue (@Long-jia-x), Goldbach commit
8903271b625a0c6b0948152ea37248092a29ea9c. The mathematical development uses
Liam Price's P89 work and credits the other sources in Hexagon 2612.12616v1.
This wrapper is not a new proof or a Palomar submission.
-/
module

public import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb

/-! # Exact negative statement of Erdős Problem 661 (unfolded FC target) -/

@[expose] public section

namespace Xue661Audit

/-- No little-o improvement over the stated benchmark for disjoint equal-sized planar sets. -/
theorem negativeMain : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let m (n : ℕ) := sInf {k : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
  ((A.product B).image (fun p => dist p.1 p.2)).card = k};
(fun n : ℕ => (m n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log n))
)) := by
  exact Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb

end Xue661Audit
