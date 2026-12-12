/-
  Collatz paid-cut ProofAtlas — core-only Lean 4.36, no imports.

  Mechanism (candidate, novelty vs. literature unestablished):
  a *macro paid edge* is a finite ordinary step-path whose endpoint rank
  strictly drops, even if intermediate ranks rise ("borrowing").
  Paid paths are built from macro edges.  Two dual certificates govern
  every cut:
    * first-exit extraction — any paid path from inside a cut to outside
      contains a real step that crosses the cut and pays;
    * obstruction — a cut with no paid crossing step admits no paid
      escape path of any length.
  An atlas cover (a paying chart above a budget) then yields a paid path
  to budget and a Bellman induction principle.  Equal-rank crossings
  never pay, and undirected reachability does not imply paid reachability.

  Collatz instantiation: even starts pay in one step; starts ≡ 1 (mod 4),
  n > 1, pay in three steps as a macro edge (the first step borrows).
  The exact residual class for these charts is n ≡ 3 (mod 4): its
  two-step endpoint is strictly above the start.  This file does NOT
  prove the Collatz conjecture; it certifies the atlas mechanism and
  pins the residual class the next chart must cover.
-/

namespace CollatzPaidCut

/-- A paid edge: endpoint rank strictly below start rank.
    Numeric descent of the value is not the criterion; rank descent is. -/
def Paid {α : Type} (rank : α → Nat) (a b : α) : Prop :=
  rank b < rank a

/-- Ordinary step-path, intermediates unrestricted (they may borrow). -/
inductive StepPath {α : Type} (step : α → α → Prop) : α → α → Nat → Prop where
  | refl (a : α) : StepPath step a a 0
  | step {a b c : α} {n : Nat} :
      step a b → StepPath step b c n → StepPath step a c (n + 1)

/-- A macro paid edge: a nonempty ordinary path whose endpoint pays.
    Intermediate ranks may rise; only the endpoint comparison counts. -/
def MacroPaid {α : Type} (step : α → α → Prop) (rank : α → Nat) (a b : α) : Prop :=
  (∃ n, StepPath step a b n ∧ 0 < n) ∧ Paid rank a b

/-- A paid path: every macro edge pays.  Length counts macro edges. -/
inductive PaidPath {α : Type} (step : α → α → Prop) (rank : α → Nat) :
    α → α → Nat → Prop where
  | refl (a : α) : PaidPath step rank a a 0
  | step {a b c : α} {n : Nat} :
      step a b → Paid rank a b → PaidPath step rank b c n →
      PaidPath step rank a c (n + 1)

/-! ## Telescoping: rank drop bounds paid length -/

theorem paidPath_rank_add_le {α : Type} {step : α → α → Prop} {rank : α → Nat}
    {a b : α} {n : Nat} (h : PaidPath step rank a b n) :
    rank b + n ≤ rank a := by
  induction h with
  | refl a => simp
  | step _hstep hpaid _hpath ih =>
      unfold Paid at hpaid
      omega

/-- No paid cycle of positive length: payment cannot return to its start. -/
theorem paidPath_cycle_length_eq_zero {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {a : α} {n : Nat} (h : PaidPath step rank a a n) :
    n = 0 := by
  have hle := paidPath_rank_add_le h
  omega

/-- An equal-or-higher-rank endpoint is unreachable by a positive paid path.
    In particular a crossing costing exactly the parent rank is unpaid. -/
theorem no_positive_paidPath_to_ge_rank {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {a b : α} {n : Nat}
    (h : PaidPath step rank a b n) (hge : rank a ≤ rank b) :
    n = 0 := by
  have hle := paidPath_rank_add_le h
  omega

/-- Payment is directed: the reverse of a paid edge never pays.
    Undirected paid-graph reachability therefore buys nothing by itself. -/
theorem paid_reverse_not_paid {α : Type} {rank : α → Nat} {a b : α}
    (h : Paid rank a b) : ¬ Paid rank b a := by
  unfold Paid at h ⊢
  omega

/-! ## The cut dual: first-exit extraction vs. obstruction -/

/-- First-exit extraction.  Any paid path from inside a cut `P` to outside
    contains a real step crossing `P` outward that pays.  The crossing
    certificate is one edge, not the whole path. -/
theorem exists_paid_crossing_of_paidPath {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {P : α → Prop} {a b : α} {n : Nat}
    (h : PaidPath step rank a b n) :
    P a → ¬ P b → ∃ x y, P x ∧ ¬ P y ∧ step x y ∧ Paid rank x y := by
  induction h with
  | refl a =>
      intro ha hb
      exact absurd ha hb
  | step hstep hpaid _hpath ih =>
      intro ha hb
      rename_i a b _c _n
      cases Classical.em (P b) with
      | inl hmid => exact ih hmid hb
      | inr hmid => exact ⟨a, b, ha, hmid, hstep, hpaid⟩

/-- Obstruction dual.  If no step crossing `P` outward pays, then no paid
    path escapes `P`, of any length.  A no-crossing cut is a complete
    obstruction certificate. -/
theorem no_paid_escape_of_no_paid_crossing {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {P : α → Prop}
    (hno : ∀ x y, P x → ¬ P y → step x y → ¬ Paid rank x y)
    {a b : α} {n : Nat} (h : PaidPath step rank a b n)
    (ha : P a) (hb : ¬ P b) : False := by
  cases exists_paid_crossing_of_paidPath h ha hb with
  | intro x hx =>
      cases hx with
      | intro y hy =>
          cases hy with
          | intro hPx hrest =>
              cases hrest with
              | intro hPy hrest2 =>
                  cases hrest2 with
                  | intro hstep hpaid =>
                      exact hno x y hPx hPy hstep hpaid

/-! ## Threshold cuts: the stacked atlas of rank levels -/

/-- The threshold cut at level `k`: states of rank above `k`. -/
def ThresholdCut {α : Type} (rank : α → Nat) (k : Nat) (a : α) : Prop :=
  k < rank a

/-- A paid edge crosses threshold `k` downward exactly when it jumps
    from above `k` to at most `k`. -/
theorem paid_crosses_threshold_iff {α : Type} {rank : α → Nat}
    {k : Nat} {a b : α} (_h : Paid rank a b) :
    (ThresholdCut rank k a ∧ ¬ ThresholdCut rank k b) ↔
      (rank b ≤ k ∧ k < rank a) := by
  unfold ThresholdCut
  constructor
  · intro h
    cases h with
    | intro ha hb => exact ⟨by omega, ha⟩
  · intro h
    cases h with
    | intro hb ha => exact ⟨ha, by omega⟩

/-- No paid edge crosses any threshold upward.  The stacked threshold
    cuts are one-way: payment only ever moves down the atlas. -/
theorem paid_never_crosses_threshold_upward {α : Type} {rank : α → Nat}
    {k : Nat} {a b : α} (h : Paid rank a b) :
    ¬ (rank a ≤ k ∧ k < rank b) := by
  intro hup
  cases hup with
  | intro ha hb =>
      unfold Paid at h
      omega

/-! ## Macro composition: borrowing intermediates still compose -/

theorem stepPath_append {α : Type} {step : α → α → Prop}
    {a b c : α} {n m : Nat} :
    StepPath step a b n → StepPath step b c m →
      ∃ k, StepPath step a c k ∧ k = n + m := by
  intro h1
  induction h1 with
  | refl a =>
      intro h2
      exact ⟨m, h2, by simp⟩
  | step hstep _hpath ih =>
      intro h2
      cases ih h2 with
      | intro k hk =>
          cases hk with
          | intro hpath hkEq =>
              exact ⟨k + 1, StepPath.step hstep hpath, by omega⟩

/-- Macro paid edges compose: two borrowing excursions whose endpoints
    pay concatenate to one macro edge whose endpoint pays. -/
theorem macroPaid_trans {α : Type} {step : α → α → Prop} {rank : α → Nat}
    {a b c : α}
    (h1 : MacroPaid step rank a b) (h2 : MacroPaid step rank b c) :
    MacroPaid step rank a c := by
  cases h1 with
  | intro hpath1 hpaid1 =>
      cases h2 with
      | intro hpath2 hpaid2 =>
          cases hpath1 with
          | intro n hn =>
              cases hn with
              | intro hp1 hnPos =>
                  cases hpath2 with
                  | intro m hm =>
                      cases hm with
                      | intro hp2 hmPos =>
                          cases stepPath_append hp1 hp2 with
                          | intro k hk =>
                              cases hk with
                              | intro hp hkEq =>
                                  refine ⟨⟨k, hp, by omega⟩, ?_⟩
                                  unfold Paid at hpaid1 hpaid2 ⊢
                                  omega

/-! ## Atlas cover: charts above a budget reach the budget -/

/-- An atlas cover at budget `B`: every state above budget has a chart,
    i.e. a real step to a paying endpoint.  Instantiate `step` with
    `MacroPaid` to let charts borrow through intermediate states. -/
def AtlasCover {α : Type} (step : α → α → Prop) (rank : α → Nat) (B : Nat) : Prop :=
  ∀ a, B < rank a → ∃ b, step a b ∧ Paid rank a b

/-- Cover ⟹ paid path to budget, with macro length at most the rank. -/
theorem atlas_reaches_budget {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {B : Nat}
    (cover : AtlasCover step rank B) (a : α) :
    ∃ b n, PaidPath step rank a b n ∧ rank b ≤ B ∧ n ≤ rank a := by
  cases Classical.em (rank a ≤ B) with
  | inl h =>
      exact ⟨a, 0, PaidPath.refl a, h, Nat.zero_le _⟩
  | inr h =>
      cases cover a (by omega) with
      | intro b hb =>
          cases hb with
          | intro hstep hpaid =>
              cases atlas_reaches_budget cover b with
              | intro c hc =>
                  cases hc with
                  | intro n hn =>
                      cases hn with
                      | intro hpath hrest =>
                          cases hrest with
                          | intro hcB _hnle =>
                              refine ⟨c, n + 1, PaidPath.step hstep hpaid hpath, hcB, ?_⟩
                              have hle := paidPath_rank_add_le hpath
                              unfold Paid at hpaid
                              omega
termination_by rank a
decreasing_by
  unfold Paid at hpaid
  exact hpaid

/-- Bellman induction from an atlas: if `Q` holds at budget and every
    paying chart step preserves `Q` backwards, `Q` holds everywhere.
    The chart chooses the paying child; no all-children hypothesis. -/
theorem q_of_paidPath_to_budget {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {B : Nat} {Q : α → Prop}
    (base : ∀ a, rank a ≤ B → Q a)
    (chart : ∀ a b, step a b → Paid rank a b → Q b → Q a)
    {a b : α} {n : Nat} (h : PaidPath step rank a b n) :
    rank b ≤ B → Q a := by
  induction h with
  | refl a =>
      intro hb
      exact base a hb
  | step hstep hpaid _hpath ih =>
      intro hb
      rename_i a b _c _n
      exact chart a b hstep hpaid (ih hb)

theorem bellman_of_atlas {α : Type} {step : α → α → Prop}
    {rank : α → Nat} {B : Nat} {Q : α → Prop}
    (cover : AtlasCover step rank B)
    (base : ∀ a, rank a ≤ B → Q a)
    (chart : ∀ a b, step a b → Paid rank a b → Q b → Q a)
    (a : α) : Q a := by
  cases atlas_reaches_budget cover a with
  | intro b hb =>
      cases hb with
      | intro n hn =>
          cases hn with
          | intro hpath hrest =>
              cases hrest with
              | intro hbB _hnle =>
                  exact q_of_paidPath_to_budget base chart hpath hbB

/-! ## Falsifier control: undirected step, no paid path -/

def boolRank : Bool → Nat := fun b => if b then 1 else 0

/-- The undirected edge `false — true` exists, the paid direction is
    `true → false`, and no paid path goes `false → true`.  Direction
    and rank are load-bearing; symmetrising the graph buys nothing. -/
theorem undirected_step_no_paid_path :
    (fun a b : Bool => a ≠ b) false true ∧
    (∃ n, PaidPath (fun a b : Bool => a ≠ b) boolRank true false n) ∧
    ¬ ∃ n, PaidPath (fun a b : Bool => a ≠ b) boolRank false true n := by
  refine ⟨by decide, ⟨1, PaidPath.step (by decide) ?_ (PaidPath.refl false)⟩, ?_⟩
  · unfold Paid boolRank
    decide
  · intro h
    cases h with
    | intro n hn =>
        have hle := paidPath_rank_add_le hn
        simp [boolRank] at hle

/-! ## Collatz instantiation -/

def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzStep (a b : Nat) : Prop :=
  collatz a = b

theorem collatz_even {n : Nat} (h : n % 2 = 0) : collatz n = n / 2 := by
  unfold collatz
  simp [h]

theorem collatz_odd {n : Nat} (h : n % 2 ≠ 0) : collatz n = 3 * n + 1 := by
  unfold collatz
  simp [h]

/-- Even chart: one ordinary step pays (rank = identity). -/
theorem collatz_even_macroPaid {n : Nat} (hn : 0 < n) (he : n % 2 = 0) :
    MacroPaid collatzStep id n (n / 2) := by
  refine ⟨⟨1, StepPath.step (collatz_even he) (StepPath.refl _), by omega⟩, ?_⟩
  show n / 2 < n
  omega

/-- 1-mod-4 chart: three ordinary steps pay as one macro edge.
    The first step borrows (`4k+1 ↦ 12k+4`); the endpoint `3k+1` pays. -/
theorem collatz_one_mod_four_macroPaid {k : Nat} (hk : 0 < k) :
    MacroPaid collatzStep id (4 * k + 1) (3 * k + 1) := by
  have h1 : collatz (4 * k + 1) = 12 * k + 4 := by
    rw [collatz_odd (by omega)]
    omega
  have h2 : collatz (12 * k + 4) = 6 * k + 2 := by
    rw [collatz_even (by omega)]
    omega
  have h3 : collatz (6 * k + 2) = 3 * k + 1 := by
    rw [collatz_even (by omega)]
    omega
  refine ⟨⟨3, StepPath.step h1 (StepPath.step h2 (StepPath.step h3 (StepPath.refl _))),
    by omega⟩, ?_⟩
  show 3 * k + 1 < 4 * k + 1
  omega

/-- Partial atlas: every `n > 1` outside the residual class has a macro
    chart.  This is a cover of the complement of `3 (mod 4)`, not of `ℕ`. -/
theorem collatz_macro_chart_except_three_mod_four {n : Nat}
    (hn : 1 < n) (h : n % 4 ≠ 3) :
    ∃ b, MacroPaid collatzStep id n b := by
  cases Classical.em (n % 2 = 0) with
  | inl he =>
      exact ⟨n / 2, collatz_even_macroPaid (by omega) he⟩
  | inr he =>
      have h4 : n % 4 = 1 := by omega
      cases (show ∃ k, n = 4 * k + 1 from ⟨n / 4, by omega⟩) with
      | intro k hk =>
          have hk0 : 0 < k := by omega
          refine ⟨3 * k + 1, ?_⟩
          rw [hk]
          exact collatz_one_mod_four_macroPaid hk0

/-- Atlas dichotomy with exact residual: above budget 1, either a macro
    chart pays, or the start lies in the residual class `3 (mod 4)`.
    The next chart must cover exactly that class (or a subclass with a
    longer borrowing excursion); nothing else is missing. -/
theorem collatz_chart_or_three_mod_four {n : Nat} (hn : 1 < n) :
    (∃ b, MacroPaid collatzStep id n b) ∨ n % 4 = 3 := by
  cases Classical.em (n % 4 = 3) with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl (collatz_macro_chart_except_three_mod_four hn h)

/-- Boundary control: the residual class does not pay in two steps;
    its two-step endpoint is strictly above the start.  A 3-mod-4 chart
    needs a longer excursion or a different rank — short macros fail. -/
theorem collatz_three_mod_four_two_step_unpaid {n : Nat} (h : n % 4 = 3) :
    n < collatz (collatz n) ∧ ¬ Paid id n (collatz (collatz n)) := by
  cases (show ∃ k, n = 4 * k + 3 from ⟨n / 4, by omega⟩) with
  | intro k hk =>
      have h1 : collatz n = 12 * k + 10 := by
        rw [hk, collatz_odd (by omega)]
        omega
      have h2 : collatz (collatz n) = 6 * k + 5 := by
        rw [h1, collatz_even (by omega)]
        omega
      refine ⟨by omega, ?_⟩
      show ¬ collatz (collatz n) < n
      omega

/-- Boundary control: `1 ↦ 4 ↦ 2 ↦ 1` returns at exactly the parent
    rank, so it is not a paid macro edge.  Budget states are base cases,
    not chart targets. -/
theorem collatz_one_three_step_exact_return :
    collatz (collatz (collatz 1)) = 1 ∧
    ¬ Paid id 1 (collatz (collatz (collatz 1))) := by
  refine ⟨by decide, ?_⟩
  unfold Paid
  decide

/-- Macro paid paths for Collatz telescope against the identity rank:
    macro length plus endpoint is at most the start. -/
theorem collatz_macroPath_rank_add_le {a b n : Nat}
    (h : PaidPath (MacroPaid collatzStep id) id a b n) :
    b + n ≤ a :=
  paidPath_rank_add_le h

#print axioms paidPath_rank_add_le
#print axioms exists_paid_crossing_of_paidPath
#print axioms no_paid_escape_of_no_paid_crossing
#print axioms macroPaid_trans
#print axioms atlas_reaches_budget
#print axioms bellman_of_atlas
#print axioms undirected_step_no_paid_path
#print axioms collatz_even_macroPaid
#print axioms collatz_one_mod_four_macroPaid
#print axioms collatz_chart_or_three_mod_four
#print axioms collatz_three_mod_four_two_step_unpaid
#print axioms collatz_one_three_step_exact_return

end CollatzPaidCut
