import TenAdaptive
import ElevenPanel
import ElevenWitness
import ProbeCapacity

/-!
# Exact probe budgets and the last square resolved by four readings

Both protocols know the complete report before the first cell reading.
A fixed protocol chooses the entire list before seeing any cell values.
An adaptive protocol may instead use the preceding outcomes. Repeated
probes count towards the budget, allowing padding on nonempty rectangles.
-/

namespace MomentTomography

variable {m n d e : ℕ}

/-- For each report fibre, one list of d cells separates all its members. -/
def FixedBudget (m n d : ℕ) : Prop :=
  ∀ R : Grid m n, ∃ q : Fin d → Fin m × Fin n, ∀ P Q : Grid m n,
    SameReports R P → SameReports R Q →
    (∀ k, P (q k).1 (q k).2 = Q (q k).1 (q k).2) → P = Q

/-- For each report fibre, a binary decision tree of depth d suffices. -/
def AdaptiveBudget (m n d : ℕ) : Prop :=
  ∀ R : Grid m n, Resolves d (SameReports R)

private theorem follows_list (q : Fin d → Fin m × Fin n) {S : Grid m n → Prop}
    (sep : ∀ P Q, S P → S Q → (∀ k, P (q k).1 (q k).2 = Q (q k).1 (q k).2) → P = Q) :
    Resolves d S := by
  induction d generalizing S with
  | zero => exact fun P Q hp hq => sep P Q hp hq (fun k => Fin.elim0 k)
  | succ d ih =>
    refine ⟨(q 0).1, (q 0).2, fun _ => ih (fun k => q k.succ) ?_⟩
    rintro P Q ⟨hp, ep⟩ ⟨hq, eq⟩ tail
    apply sep P Q hp hq
    intro i
    cases i using Fin.cases with
    | zero => exact ep.trans eq.symm
    | succ k => exact tail k

/-- A fixed list is a tree that uses the same remaining probes in both branches. -/
theorem FixedBudget.adaptive (h : FixedBudget m n d) : AdaptiveBudget m n d := by
  intro R
  obtain ⟨q, sep⟩ := h R
  exact follows_list q sep

theorem FixedBudget.mono (h : FixedBudget m n d) (hm : 0 < m) (hn : 0 < n)
    (hde : d ≤ e) : FixedBudget m n e := by
  intro R
  obtain ⟨q, sep⟩ := h R
  let q' (i : Fin e) := if hi : i.val < d then q ⟨i.val, hi⟩ else (⟨0, hm⟩, ⟨0, hn⟩)
  refine ⟨q', fun P Q hp hq eq => sep P Q hp hq (fun i => ?_)⟩
  simpa [q', Fin.castLE] using eq (Fin.castLE hde i)

private theorem extend_tree {S : Grid m n → Prop} (hm : 0 < m) (hn : 0 < n)
    (tree : Resolves d S) : Resolves (d+1) S := by
  induction d generalizing S with
  | zero =>
    exact ⟨⟨0, hm⟩, ⟨0, hn⟩, fun _ P Q hp hq => tree P Q hp.1 hq.1⟩
  | succ d ih =>
    obtain ⟨i, j, children⟩ := tree
    exact ⟨i, j, fun b => ih (children b)⟩

theorem AdaptiveBudget.mono (h : AdaptiveBudget m n d) (hm : 0 < m) (hn : 0 < n)
    (hde : d ≤ e) : AdaptiveBudget m n e := by
  intro R
  induction hde with
  | refl => exact h R
  | step _ ih => exact extend_tree hm hn ih

private theorem panel_budget (hm : 4 < m) (hn : 4 < n) (um : m ≤ 11) (un : n ≤ 11) :
    FixedBudget m n 4 := by
  let q (k : Fin 4) : Fin m × Fin n :=
    (if k.val < 2 then ⟨3, by omega⟩ else ⟨4, hm⟩,
     if k.val = 0 ∨ k.val = 2 then ⟨3, by omega⟩ else ⟨4, hn⟩)
  exact fun _ => ⟨q, fun _ _ hp hq eq =>
    four_panel um un hm hn (common_reports hp hq) (eq 0) (eq 1) (eq 2) (eq 3)⟩

/-- The sharp fixed budget on all nine rectangles with each side between
nine and eleven inclusive, even for lists chosen after the report. -/
theorem fixed_budget_iff (hm : 9 ≤ m) (hn : 9 ≤ n) (um : m ≤ 11) (un : n ≤ 11) :
    FixedBudget m n d ↔ 4 ≤ d := by
  constructor
  · intro h
    by_contra small
    have three := h.mono (by omega) (by omega) (show d ≤ 3 by omega)
    obtain ⟨q, sep⟩ := three (padGrid (sample9 0))
    obtain ⟨P, Q, hp, hq, ne, a, b, c⟩ := padded_three_fixed_fail hm hn (q 0) (q 1) (q 2)
    apply ne
    apply sep P Q hp hq
    intro i
    fin_cases i <;> assumption
  · exact fun hd => (panel_budget (by omega) (by omega) um un).mono (by omega) (by omega) hd

/-- Adaptive probes save exactly one reading when both sides are nine or ten. -/
theorem adaptive_budget_iff (hm : 9 ≤ m) (hn : 9 ≤ n) (um : m ≤ 10) (un : n ≤ 10) :
    AdaptiveBudget m n d ↔ 3 ≤ d := by
  constructor
  · intro h
    by_contra small
    have two := h.mono (by omega) (by omega) (show d ≤ 2 by omega)
    exact padded_two_adaptive_fail hm hn (two _)
  · intro hd
    have three : AdaptiveBudget m n 3 := fun R =>
      resolves_of_padGrid (by omega) (by omega) um un R (adaptive_ten _)
    exact three.mono (by omega) (by omega) hd

/-- The ten-image obstruction removes the saving on the eleven-square. -/
theorem adaptive_eleven_iff : AdaptiveBudget 11 11 d ↔ 4 ≤ d := by
  constructor
  · intro h
    by_contra small
    have three := h.mono (by decide) (by decide) (show d ≤ 3 by omega)
    exact three_adaptive_fail_ge_eleven (Nat.le_refl 11) (Nat.le_refl 11) (three _)
  · intro hd
    exact ((fixed_budget_iff (m := 11) (n := 11) (by decide) (by decide)
      (by decide) (by decide)).mpr hd).adaptive

/-- Four adaptive probes suffice through side eleven. A common report
with seventeen images defeats every such tree at all larger sides. -/
theorem adaptive_four_iff (hn : 9 ≤ n) : AdaptiveBudget n n 4 ↔ n ≤ 11 := by
  constructor
  · intro h
    by_contra big
    exact four_adaptive_fail_ge_twelve (show 12 ≤ n by omega) (show 12 ≤ n by omega) (h _)
  · intro un
    exact (panel_budget (by omega) (by omega) un un).adaptive

theorem fixed_four_iff (hn : 9 ≤ n) : FixedBudget n n 4 ↔ n ≤ 11 :=
  ⟨fun h => (adaptive_four_iff hn).mp h.adaptive,
   fun un => panel_budget (by omega) (by omega) un un⟩

private def marks (hn : 11 ≤ n) (i : Fin (n-9)) : Fin n :=
  ⟨if i.val < 2 then i.val + 3 else i.val + 9, by split <;> omega⟩

/-- Read positions 3, 4 and all positions beyond the first eleven.
The remaining uncertainty is supported on the first eleven positions. -/
private theorem line_of_marks (hn : 11 ≤ n) (v : Fin n → ℤ) (ht : Ternary v)
    (hz : ZeroMoments v) (h : ∀ i, v (marks hn i) = 0) : v = 0 := by
  let w (i : Fin 11) := v (Fin.castLE hn i)
  have pad : (padTo w : Fin n → ℤ) = v := by
    funext i
    unfold padTo
    split
    · rfl
    · let j : Fin (n-9) := ⟨i.val - 9, by omega⟩
      have eq : marks hn j = i := by
        apply Fin.ext
        simp only [marks, j]
        split <;> omega
      exact ((congrArg v eq).symm.trans (h j)).symm
  have zero : ZeroMoments w := by
    rw [← pad] at hz
    unfold ZeroMoments at hz
    rw [moment_padTo hn, moment_padTo hn, moment_padTo hn] at hz
    exact hz
  have hw : w = 0 := axis_panel (Nat.le_refl 11) (by decide) w (fun _ => ht _) zero
    (h ⟨0, by omega⟩) (h ⟨1, by omega⟩)
  rw [← pad, hw]
  funext i
  unfold padTo
  split <;> rfl

/-- Reusing the eleven-position pair gives an explicit fixed design on
every larger rectangle, saving nine entire positions on each axis. -/
theorem fixed_large_rectangle (hm : 11 ≤ m) (hn : 11 ≤ n) :
    FixedBudget m n ((m-9)*(n-9)) := by
  let index : (Fin (m-9) × Fin (n-9)) ≃ Fin ((m-9)*(n-9)) :=
    Fintype.equivFinOfCardEq (by simp)
  let q (k : Fin ((m-9)*(n-9))) :=
    (marks hm (index.symm k).1, marks hn (index.symm k).2)
  refine fun _ => ⟨q, fun P Q hp hq eq => ?_⟩
  have h := common_reports hp hq
  have row (i : Fin (m-9)) : diff P Q (marks hm i) = 0 := by
    apply line_of_marks hn _ (diff_ternary P Q _) (h.1 _)
    intro j
    apply (diff_cell_zero _ _ _ _).2
    simpa [q] using eq (index (i,j))
  apply (diff_zero_iff P Q).1
  funext i j
  exact congrFun (line_of_marks hm _ (fun k => diff_ternary P Q k j) (h.2 j)
    (fun k => congrFun (row k) j)) i

/-- Both budgets are within a logarithmic number of bits per line of
reading the whole image, including when fixed probes depend on the report. -/
theorem large_rectangle_bounds {a b : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (am : m < 2^a) (bn : n < 2^b) :
    FixedBudget m n ((m-9)*(n-9)) ∧
      ∀ t, AdaptiveBudget m n t → m*n ≤ 6*b*m + 6*a*n + t :=
  ⟨fixed_large_rectangle hm hn, fun _ h => quadratic_probe_bits am bn h⟩

#print axioms fixed_large_rectangle
#print axioms large_rectangle_bounds
#print axioms FixedBudget.adaptive
#print axioms FixedBudget.mono
#print axioms AdaptiveBudget.mono
#print axioms fixed_budget_iff
#print axioms adaptive_budget_iff
#print axioms adaptive_eleven_iff
#print axioms adaptive_four_iff
#print axioms fixed_four_iff

end MomentTomography
