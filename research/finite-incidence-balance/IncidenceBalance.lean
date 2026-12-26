import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A finite incidence balance certificate

The balance obstruction for prescribed transversal gaps is an instance of a
signed label ledger. Edgewise conservation gives exact balance of the demanded
incidences, but does not ensure that even a single edge has a legal class.

Independent implementation inspired by Emma Vine, `group-transversals`,
`Groups.TheoremBalance` and `Groups.IsCompletion`.
-/
namespace IncidenceBalance

open Finset
open scoped BigOperators

section Ledger
variable {E V I A : Type*} [Fintype E] [Fintype V]
  [DecidableEq V] [DecidableEq I] [AddCommGroup A]

/-- A color's actual multiplicity at a named vertex. -/
def load (inc : E → Finset V) (f : E → I) (i : I) (v : V) : ℕ :=
  (univ.filter fun e => f e = i ∧ v ∈ inc e).card

/-- Signed additive valuation of a prescribed multiplicity. -/
def charge (label : V → A) (d : V → ℕ) : A :=
  ∑ v, d v • label v

/-- Valuation of all named incidences of one edge. -/
def edgeCharge (inc : E → Finset V) (label : V → A) (e : E) : A :=
  ∑ v ∈ inc e, label v

/-- Exact double-entry identity, valid with repeated vertices across edges. -/
theorem charge_load (inc : E → Finset V) (label : V → A) (f : E → I) (i : I) :
    charge label (load inc f i) =
      ∑ e ∈ univ.filter (fun e => f e = i), edgeCharge inc label e := by
  classical
  calc
    _ = ∑ v : V, ∑ e : E, if f e = i ∧ v ∈ inc e then label v else 0 := by
      unfold charge
      apply sum_congr rfl
      intro v _
      unfold load
      rw [← sum_const, sum_filter]
    _ = ∑ e : E, ∑ v : V, if f e = i ∧ v ∈ inc e then label v else 0 :=
      sum_comm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases h : f e = i
      · simp only [h, true_and, ite_true]
        rw [← sum_filter]
        have hs : univ.filter (fun v => v ∈ inc e) = inc e := by ext v; simp
        rw [hs, edgeCharge]
      · simp [h]

/-- The remaining signed boundary after charging actual incidences. -/
def defect (label : V → A) (d actual : V → ℕ) : A :=
  charge label d - charge label actual

theorem defect_eq (inc : E → Finset V) (label : V → A) (f : E → I) (i : I)
    (d : V → ℕ) :
    defect label d (load inc f i) =
      charge label d - ∑ e ∈ univ.filter (fun e => f e = i), edgeCharge inc label e := by
  rw [defect, charge_load]

/-- Neutral edges leave the entire boundary charge unchanged, for every assignment. -/
theorem defect_of_neutral (inc : E → Finset V) (label : V → A) (f : E → I) (i : I)
    (d : V → ℕ) (h : ∀ e, edgeCharge inc label e = 0) :
    defect label d (load inc f i) = charge label d := by
  rw [defect_eq]
  simp [h]

/-- Matching the demanded ledger forces its signed charge to vanish. -/
theorem charge_zero_of_exact (inc : E → Finset V) (label : V → A) (f : E → I)
    (i : I) (d : V → ℕ) (h : ∀ e, edgeCharge inc label e = 0)
    (he : ∀ v, load inc f i v = d v) : charge label d = 0 := by
  have hd : d = load inc f i := funext (fun v => (he v).symm)
  rw [hd, charge_load]
  simp [h]

/-- A forbidden name has demand zero; every other name has demand one. -/
def gapDemand (U : I → Finset V) (i : I) (v : V) : ℕ :=
  if v ∈ U i then 0 else 1

/-- Exact prescribed-gap completion on an actual finite edge type. -/
def Completion (inc : E → Finset V) (U : I → Finset V) (f : E → I) : Prop :=
  ∀ i v, load inc f i v = gapDemand U i v

omit [Fintype V] in
theorem load_pos_of_inc (inc : E → Finset V) (f : E → I) (e : E) (v : V)
    (h : v ∈ inc e) : 0 < load inc f (f e) v := by
  unfold load
  apply card_pos.mpr
  exact ⟨e, by simp [h]⟩

/-- A real completion must give each edge a class whose forbidden names it avoids. -/
omit [Fintype V] in
theorem legal_class_of_completion (inc : E → Finset V) (U : I → Finset V) (f : E → I)
    (h : Completion inc U f) (e : E) : ∃ i, Disjoint (inc e) (U i) := by
  refine ⟨f e, disjoint_left.mpr ?_⟩
  intro v hv hu
  have hp := load_pos_of_inc inc f e v hv
  rw [h (f e) v, gapDemand, ite_eq_left hu] at hp
  exact (Nat.not_lt_zero 0) hp

/-- An edge individually blocked in every class rules out completion. -/
omit [Fintype V] in
theorem impossible_of_blocked (inc : E → Finset V) (U : I → Finset V) (e : E)
    (h : ∀ i, ∃ v, v ∈ inc e ∧ v ∈ U i) : ¬ ∃ f, Completion inc U f := by
  rintro ⟨f, hf⟩
  obtain ⟨i, hi⟩ := legal_class_of_completion inc U f hf e
  obtain ⟨v, hv, hu⟩ := h i
  exact disjoint_left.mp hi hv hu

/-- The charge of omitted names equals the charge of all names in a neutral completion. -/
theorem omitted_charge (inc : E → Finset V) (label : V → A)
    (U : I → Finset V) (f : E → I) (hf : Completion inc U f)
    (hn : ∀ e, edgeCharge inc label e = 0) (i : I) :
    ∑ v ∈ U i, label v = ∑ v : V, label v := by
  classical
  have hz := charge_zero_of_exact inc label f i (gapDemand U i) hn (hf i)
  have he : charge label (gapDemand U i) + ∑ v ∈ U i, label v =
      ∑ v : V, label v := by
    unfold charge gapDemand
    have hU : univ.filter (fun v : V => v ∈ U i) = U i := by ext v; simp
    rw [← hU, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : v ∈ U i <;> simp [h]
  simpa [hz] using he

end Ledger

section GroupTable
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

/-- Tagged row, column and symbol names. -/
abbrev Name (G : Type*) := Fin 3 × G

/-- Three distinct names attached to one additive group-table cell. -/
def cellNames (e : G × G) : Finset (Name G) :=
  {(0, e.1), (1, e.2), (2, e.1 + e.2)}

/-- The symbol has opposite valuation from a row or column. -/
def groupLabel (v : Name G) : G :=
  if v.1 = 2 then -v.2 else v.2

omit [Fintype G] in
theorem cell_neutral (e : G × G) : edgeCharge cellNames groupLabel e = 0 := by
  simp [edgeCharge, cellNames, groupLabel, ← add_assoc]

/-- Exactly the additive form of the donor's group-table gap balance. -/
def Balanced (U : Finset (Name G)) : Prop :=
  (∑ v ∈ U.filter (fun v => v.1 = 0), v.2) +
    (∑ v ∈ U.filter (fun v => v.1 = 1), v.2) =
      (∑ v ∈ U.filter (fun v => v.1 = 2), v.2) + ∑ g : G, g

omit [Fintype G] [DecidableEq G] in
theorem groupLabel_sum (U : Finset (Name G)) :
    (∑ v ∈ U, groupLabel v) =
      (∑ v ∈ U.filter (fun v => v.1 = 0), v.2) +
      (∑ v ∈ U.filter (fun v => v.1 = 1), v.2) -
      (∑ v ∈ U.filter (fun v => v.1 = 2), v.2) := by
  have h (v : Name G) : groupLabel v =
      (if v.1 = 0 then v.2 else 0) + (if v.1 = 1 then v.2 else 0) -
        (if v.1 = 2 then v.2 else 0) := by
    obtain ⟨k, a⟩ := v
    fin_cases k <;> simp [groupLabel]
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← sum_filter]

omit [DecidableEq G] in
theorem total_groupLabel : (∑ v : Name G, groupLabel v) = ∑ g : G, g := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [groupLabel]
  rw [sum_neg_distrib, add_neg_cancel_right]

/-- The exact finite group-table implication; no asymptotic hypothesis. -/
theorem group_balance_of_completion (E : Finset (G × G)) (U : I → Finset (Name G))
    (f : E → I) (h : Completion (fun e : E => cellNames e.val) U f) (i : I) :
    Balanced (U i) := by
  have hb := omitted_charge (fun e : E => cellNames e.val) groupLabel U f h
    (fun e => cell_neutral e.val) i
  rw [groupLabel_sum, total_groupLabel] at hb
  exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)

variable [Fintype I]

/-- The donor's numerical gap conditions for an additive table, with bound K. -/
def NumericalGaps (K : ℕ) (E : Finset (G × G)) (U : I → Finset (Name G)) : Prop :=
  Fintype.card I = Fintype.card G ∧
    (∀ v, (univ.filter (fun e : G × G => e ∉ E ∧ v ∈ cellNames e)).card =
      (univ.filter (fun i : I => v ∈ U i)).card) ∧
    (∀ v, (univ.filter (fun i : I => v ∈ U i)).card ≤ K) ∧
    (∀ i k, ((U i).filter (fun v => v.1 = k)).card =
      ((U i).filter (fun v => v.1 = 0)).card) ∧
    ∀ i, ((U i).filter (fun v => v.1 = 0)).card ≤ K

end GroupTable

section Controls

/-- Delete the three diagonal cells of the order-three cyclic table. -/
def offDiagonal : Finset (ZMod 3 × ZMod 3) := univ.filter fun e => e.1 ≠ e.2

/-- One gap of each kind per class, namely the three names of its diagonal cell. -/
def diagonalGaps (i : ZMod 3) : Finset (Name (ZMod 3)) := cellNames (i, i)

theorem small_numerical : NumericalGaps 1 offDiagonal diagonalGaps := by
  unfold NumericalGaps
  decide

theorem small_balanced : ∀ i, Balanced (diagonalGaps i) := by
  unfold Balanced
  decide

/-- The cell (0,1) is blocked by row 0, column 1 or symbol 1 respectively. -/
theorem small_impossible :
    ¬ ∃ f : offDiagonal → ZMod 3,
      Completion (fun e : offDiagonal => cellNames e.val) diagonalGaps f := by
  apply impossible_of_blocked _ _ (⟨(0, 1), by decide⟩ : offDiagonal)
  intro i
  fin_cases i
  · exact ⟨(0, 0), by decide, by decide⟩
  · exact ⟨(1, 1), by decide, by decide⟩
  · exact ⟨(2, 1), by decide, by decide⟩

/-- Full order-three table: color by column minus row, an actual completion. -/
theorem full_table_control :
    Completion (cellNames : ZMod 3 × ZMod 3 → _) (fun _ : ZMod 3 => ∅)
      (fun e => e.2 - e.1) := by
  unfold Completion
  decide

end Controls

#print axioms charge_load
#print axioms defect_eq
#print axioms defect_of_neutral
#print axioms charge_zero_of_exact
#print axioms load_pos_of_inc
#print axioms legal_class_of_completion
#print axioms impossible_of_blocked
#print axioms omitted_charge
#print axioms cell_neutral
#print axioms groupLabel_sum
#print axioms total_groupLabel
#print axioms group_balance_of_completion
#print axioms small_numerical
#print axioms small_balanced
#print axioms small_impossible
#print axioms full_table_control

end IncidenceBalance
