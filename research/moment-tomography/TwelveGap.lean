import TwelveFibre
import TwelveLower

/-!
# Exact adaptive and fixed costs on the checkerboard report

The fixed lower bound applies to every larger rectangle by zero extension.
The upper bounds in this file concern the specified report at side twelve.
-/

namespace MomentTomography

theorem fixed_five_report12_fail : ¬ FixedForReport12 5 := by
  rintro ⟨q, h⟩
  apply five_intersections_fail (fun i => (q i).1) (fun i => (q i).2)
  intro x y e
  exact switchGrid_injective hard12 hard12
    (h _ _ (switchGrid_reports _ _ x) (switchGrid_reports _ _ y) (congrFun e))

/-- An exact one-probe gap for a complete report containing seventeen grids. -/
theorem probe_gap12 :
    Resolves 5 (SameReports (switchGrid hard12 hard12 none)) ∧
    ¬ Resolves 4 (SameReports (switchGrid hard12 hard12 none)) ∧
    FixedForReport12 6 ∧ ¬ FixedForReport12 5 :=
  ⟨adaptive_exact_report12.1, adaptive_exact_report12.2,
    fixed_six_report12, fixed_five_report12_fail⟩

/-- Simulate fixed probes on a larger rectangle by replacing probes in
the added border with dummy probes. -/
theorem FixedBudget.restrict {m n u v d : ℕ} (h : FixedBudget m n d)
    (hu : 0 < u) (hv : 0 < v) (hm : u ≤ m) (hn : v ≤ n) : FixedBudget u v d := by
  intro R
  obtain ⟨q, sep⟩ := h (padGrid R)
  let proj (i : Fin d) : Fin u × Fin v :=
    (if hi : (q i).1.val < u then ⟨(q i).1.val, hi⟩ else ⟨0,hu⟩,
     if hj : (q i).2.val < v then ⟨(q i).2.val, hj⟩ else ⟨0,hv⟩)
  refine ⟨proj, fun P Q hp hq eq => padGrid_injective hm hn
    (sep _ _ (sameReports_padGrid hm hn hp) (sameReports_padGrid hm hn hq) ?_)⟩
  intro i
  by_cases hi : (q i).1.val < u
  · by_cases hj : (q i).2.val < v
    · simpa [padGrid, proj, hi, hj] using eq i
    · simp [padGrid, hi, hj]
  · simp [padGrid, hi]

/-- Five fixed probes fail on a single report, even if the fixed list
can be chosen after learning that report. -/
theorem six_fixed_necessary {m n d : ℕ}
    (hm : 12 ≤ m) (hn : 12 ≤ n) (h : FixedBudget m n d) : 6 ≤ d := by
  by_contra small
  have five := (h.restrict (by decide) (by decide) hm hn).mono
    (by decide) (by decide) (show d ≤ 5 by omega)
  exact fixed_five_report12_fail (five (switchGrid hard12 hard12 none))

#print axioms fixed_five_report12_fail
#print axioms probe_gap12
#print axioms FixedBudget.restrict
#print axioms six_fixed_necessary

end MomentTomography
