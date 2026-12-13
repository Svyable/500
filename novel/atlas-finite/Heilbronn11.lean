/-! Atlas 460, Heilbronn triangles. Goldberg (1972), coordinates scaled by 18.
See https://math.tejstead.com/heilbronn/square/11/ . No optimality input. -/
namespace Atlas.Heilbronn

abbrev Point := Int × Int
def points : List Point :=
  [(6,0),(12,0),(0,4),(18,4),(6,8),(12,8),(0,12),(18,12),(9,14),(3,18),(15,18)]

def det (u v w : Point) : Nat :=
  ((v.1-u.1)*(w.2-u.2) - (v.2-u.2)*(w.1-u.1)).natAbs

def areas (p : List Point) : List Nat :=
  p.flatMap fun u => p.flatMap fun v => p.flatMap fun w =>
    if u != v && v != w && u != w then [det u v w] else []

theorem square11 :
    points.length = 11 ∧ points.Nodup ∧
    ∀ u ∈ points, 0 ≤ u.1 ∧ u.1 ≤ 18 ∧ 0 ≤ u.2 ∧ u.2 ≤ 18 := by
  have bounds : points.all (fun u => decide (0 ≤ u.1 ∧ u.1 ≤ 18 ∧ 0 ≤ u.2 ∧ u.2 ≤ 18)) = true :=
    by decide +kernel
  exact ⟨by decide, by decide +kernel, fun u hu =>
    of_decide_eq_true (List.all_eq_true.mp bounds u hu)⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- All permutations checked. The area in the unit square is det / (2·18²). -/
theorem minimum :
    (∀ u ∈ points, ∀ v ∈ points, ∀ w ∈ points,
      u ≠ v → v ≠ w → u ≠ w → 2*18^2 ≤ 27*det u v w) ∧
    (∃ u ∈ points, ∃ v ∈ points, ∃ w ∈ points,
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ 2*18^2 = 27*det u v w) := by
  have test : points.all (fun u => points.all (fun v => points.all (fun w =>
      decide (u ≠ v → v ≠ w → u ≠ w → 2*18^2 ≤ 27*det u v w)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at test
  exact ⟨test, (6,0), by decide, (12,0), by decide, (0,4), by decide, by decide⟩

theorem critical : (areas points).length = 6 * 165 ∧
    (areas points).count 24 = 6 * 28 := by decide +kernel

#print axioms square11
#print axioms minimum
#print axioms critical
end Atlas.Heilbronn
