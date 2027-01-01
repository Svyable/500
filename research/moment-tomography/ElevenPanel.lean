import MomentTomography

/-!
# One four-cell panel for quadratic reports through side eleven

Assume entries at indices 3 and 4 of a signed line vanish. Its moments then
determine entries 0, 1 and 2 from the six positions 5 through 10. Only the
zero tail has all three recovered entries in the ternary alphabet. Padding by
zeros transports the same determining pair to every shorter line containing it.
-/

namespace MomentTomography

private def digits11 : List ℤ := [-1, 0, 1]

/-- Solve the zeroth, first and second moments for the three missing entries. -/
private def panelTest (p q r s t u : ℤ) : Prop :=
  let x := -(6*p + 10*q + 15*r + 21*s + 28*t + 36*u)
  let y := 15*p + 24*q + 35*r + 48*s + 63*t + 80*u
  let z := -(10*p + 15*q + 21*r + 28*s + 36*t + 45*u)
  (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ y ∧ y ≤ 1) → (-1 ≤ z ∧ z ≤ 1) →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0

private instance (p q r s t u : ℤ) : Decidable (panelTest p q r s t u) := by
  unfold panelTest
  infer_instance

set_option maxHeartbeats 800000 in
private theorem panelTable :
    ∀ p ∈ digits11, ∀ q ∈ digits11, ∀ r ∈ digits11, ∀ s ∈ digits11,
      ∀ t ∈ digits11, ∀ u ∈ digits11, panelTest p q r s t u := by
  decide +kernel

private theorem axis11 (v : Fin 11 → ℤ) (ht : Ternary v) (hz : ZeroMoments v)
    (h3 : v 3 = 0) (h4 : v 4 = 0) : v = 0 := by
  have mem (i : Fin 11) : v i ∈ digits11 := by
    have hi := ht i
    simp only [digits11, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := panelTable _ (mem 5) _ (mem 6) _ (mem 7) _ (mem 8) _ (mem 9) _ (mem 10)
  rcases hz with ⟨h0,h1,h2⟩
  norm_num [moment, Fin.sum_univ_succ] at h0 h1 h2
  have hx : -(6*v 5 + 10*v 6 + 15*v 7 + 21*v 8 + 28*v 9 + 36*v 10) = v 0 := by omega
  have hy : 15*v 5 + 24*v 6 + 35*v 7 + 48*v 8 + 63*v 9 + 80*v 10 = v 1 := by omega
  have hz' : -(10*v 5 + 15*v 6 + 21*v 7 + 28*v 8 + 36*v 9 + 45*v 10) = v 2 := by omega
  simp only [panelTest, hx, hy, hz'] at h
  obtain ⟨e0,e1,e2,e5,e6,e7,e8,e9,e10⟩ := h (ht 0) (ht 1) (ht 2)
  funext i
  fin_cases i <;> assumption

/-- Two marked entries detect every nonzero signed switch on lengths 5 to 11. -/
theorem axis_panel {n : ℕ} (hn : n ≤ 11) (an : 4 < n) (v : Fin n → ℤ)
    (ht : Ternary v) (hz : ZeroMoments v) (h3 : v ⟨3, by omega⟩ = 0)
    (h4 : v ⟨4, an⟩ = 0) : v = 0 := by
  by_cases e : n = 11
  · subst n
    exact axis11 v ht hz h3 h4
  let w (i : Fin (n+1)) := if h : i.val < n then v ⟨i.val, h⟩ else 0
  have hw (i : Fin n) : w i.castSucc = v i := dite_eq_left i.isLt
  have last : w (Fin.last n) = 0 := by simp [w]
  have hm (d : ℕ) : moment w d = moment v d := by
    unfold moment
    rw [Fin.sum_univ_castSucc, last, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z => z * (i.val : ℤ) ^ d) (hw i)
  have wt : Ternary w := by
    intro i
    unfold w
    split
    · exact ht _
    · decide
  have wz : ZeroMoments w := by
    unfold ZeroMoments
    rw [hm, hm, hm]
    exact hz
  have eq := axis_panel (n := n+1) (by omega) (by omega) w wt wz
    ((hw ⟨3, by omega⟩).trans h3) ((hw ⟨4, an⟩).trans h4)
  funext i
  exact (hw i).symm.trans (congrFun eq i.castSucc)
termination_by 11 - n

theorem axis_panel10 (v : Fin 10 → ℤ) (ht : Ternary v) (hz : ZeroMoments v)
    (h3 : v 3 = 0) (h4 : v 4 = 0) : v = 0 :=
  axis_panel (by decide) (by decide) v ht hz h3 h4

/-- The intersections of rows 3,4 and columns 3,4 suffice on the entire
range of rectangles. The four positions do not depend on the given report. -/
theorem four_panel {m n : ℕ} (hm : m ≤ 11) (hn : n ≤ 11) (am : 4 < m) (an : 4 < n)
    {P Q : Grid m n} (h : SameReports P Q)
    (h33 : P ⟨3, by omega⟩ ⟨3, by omega⟩ = Q ⟨3, by omega⟩ ⟨3, by omega⟩)
    (h34 : P ⟨3, by omega⟩ ⟨4, an⟩ = Q ⟨3, by omega⟩ ⟨4, an⟩)
    (h43 : P ⟨4, am⟩ ⟨3, by omega⟩ = Q ⟨4, am⟩ ⟨3, by omega⟩)
    (h44 : P ⟨4, am⟩ ⟨4, an⟩ = Q ⟨4, am⟩ ⟨4, an⟩) : P = Q := by
  have row (i : Fin m) (a : P i ⟨3, by omega⟩ = Q i ⟨3, by omega⟩)
      (b : P i ⟨4, an⟩ = Q i ⟨4, an⟩) : diff P Q i = 0 :=
    axis_panel hn an _ (diff_ternary P Q i) (h.1 i)
      ((diff_cell_zero _ _ _ _).2 a) ((diff_cell_zero _ _ _ _).2 b)
  apply (diff_zero_iff P Q).1
  funext i j
  exact congrFun (axis_panel hm am _ (fun k => diff_ternary P Q k j) (h.2 j)
    (congrFun (row _ h33 h34) j) (congrFun (row _ h43 h44) j)) i

#print axioms axis_panel
#print axioms axis_panel10
#print axioms four_panel

end MomentTomography
