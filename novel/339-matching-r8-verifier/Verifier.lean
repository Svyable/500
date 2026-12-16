/-!
Atlas #339: Erdős matching (r, n, k) = (8, 25, 3) — Lean verifier soundness.

Core Lean only (no Mathlib), no native decide, zero sorries.

What is proved here, end to end, for an arbitrary shifted family `F` of
8-sets in `[25]` (0-based vertices) with no three pairwise disjoint members:

* threshold rows: `e ≥ τ = (2,5,8,11,14,17,20,23)` componentwise forces
  `e ∉ F` (the three residue-class sets lie below `e`);
* shift rows `x_v - x_u ≤ 0` for `u ≤ v` componentwise;
* matching rows `x_a + x_b + x_c ≤ 2` for pairwise disjoint `a, b, c`;
* pair rows `x_e + x_c ≤ 1` whenever `e` dominates two pairwise-disjoint
  valid sets `a, b` both disjoint from `c` (witness-carrying form of the
  pair inequality; the canonical `β(c)` characterisation is NOT assumed —
  a certificate row must carry its witnesses `a, b`);
* exact-integer dual aggregation: nonnegative weights on valid rows give
  `∑_e A_e x_e ≤ R`, by finite-sum interchange over lists;
* checker soundness: if the exact integer bound
  `B = R + ∑_{e ∈ V, e not threshold} max 0 (D - A_e)` satisfies
  `B < D * 591262` for some `D > 0`, then `∑_{e ∈ V} x_e ≤ 591261`.

What is NOT proved here (exact remaining gap, see README):
(1) shifting/compression existence (some shifted `F'` with `|F'| = |F|`
    and no 3-matching) — everything here is downstream of shiftedness;
(2) enumeration of the 961,400 non-threshold variables as a nodup list `V`
    with `∑_{e ∈ V} x_e = |F|`;
(3) extraction of pair witnesses `a, b` for the 670,303 canonical pair
    rows as stored in `cert_full.bin.gz` (equivalently the `β(c)`
    characterisation), and translation of all 1,915,570 stored rows into
    `CertRow` terms;
(4) kernel evaluation of `B = 1210903022` at `D = 2048` from those rows.
    The numeric value is checked by the exact int64 checker in
    `novel/339-matching-r8-tail/`; here it enters only as the hypothesis
    `boundB ... < D * 591262`, whose numeric margin is verified below.
-/
namespace ProofAtlas500.MatchingR8Verifier

open Classical

/-! ## Edges, shifted families, no 3-matching (0-based vertices) -/

abbrev Edge (r : Nat) := Fin r → Nat

/-- Strictly increasing vector with entries `< n`: an `r`-subset of `[n]`. -/
def Valid {r : Nat} (n : Nat) (a : Edge r) : Prop :=
  (∀ k, a k < n) ∧ ∀ k l, k.val < l.val → a k < a l

/-- Componentwise `≤` (the shifting order). -/
def Le {r : Nat} (a b : Edge r) : Prop := ∀ k, a k ≤ b k

/-- Left-shifted: downward closed in the componentwise order. -/
def Shifted {r : Nat} (n : Nat) (F : Edge r → Prop) : Prop :=
  ∀ {a b : Edge r}, F a → Valid n b → Le b a → F b

/-- Pairwise disjoint as sets. -/
def Apart {r : Nat} (a b : Edge r) : Prop := ∀ k l, a k ≠ b l

/-- No three pairwise disjoint members. -/
def NoThree {r : Nat} (F : Edge r → Prop) : Prop :=
  ∀ {a b c : Edge r}, F a → F b → F c →
    Apart a b → Apart a c → Apart b c → False

/-- Indicator of a family, as an exact integer. -/
noncomputable def ind {r : Nat} (F : Edge r → Prop) (a : Edge r) : Int :=
  if F a then 1 else 0

theorem ind_of_mem {r : Nat} {F : Edge r → Prop} {a : Edge r} (h : F a) :
    ind F a = 1 := by simp [ind, h]

theorem ind_of_not_mem {r : Nat} {F : Edge r → Prop} {a : Edge r}
    (h : ¬ F a) : ind F a = 0 := by simp [ind, h]

theorem mem_of_ind_eq_one {r : Nat} {F : Edge r → Prop} {a : Edge r}
    (h : ind F a = 1) : F a := by
  exact Classical.byContradiction fun hF => by
    rw [ind_of_not_mem hF] at h
    omega

theorem ind_bounds {r : Nat} (F : Edge r → Prop) (a : Edge r) :
    0 ≤ ind F a ∧ ind F a ≤ 1 := by
  by_cases h : F a <;> simp [ind, h]

/-! ## Threshold rows: `e ≥ τ` is forbidden in a shifted no-3-matching family -/

/-- The threshold vector `τ k = 3k + 2`; at `r = 8`,
`τ = (2,5,8,11,14,17,20,23)`. -/
def tau {r : Nat} : Edge r := fun k => 3 * k.val + 2

/-- The `i`-th residue-class set `k ↦ 3k + i`, for `i ∈ {0,1,2}`. -/
def residue {r : Nat} (i : Nat) : Edge r := fun k => 3 * k.val + i

theorem valid_residue {r n i : Nat} (hi : i ≤ 2) (hn : 3 * r ≤ n) :
    Valid n (residue i : Edge r) := by
  constructor
  · intro k
    have hk := k.isLt
    simp only [residue]
    omega
  · intro k l h
    simp only [residue]
    omega

theorem apart_residue {r i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (hij : i ≠ j) :
    Apart (residue i : Edge r) (residue j) := by
  intro k l h
  simp only [residue] at h
  omega

theorem le_residue_tau {r i : Nat} (hi : i ≤ 2) :
    Le (residue i : Edge r) tau := by
  intro k
  simp only [residue, tau]
  omega

theorem le_trans' {r : Nat} {a b c : Edge r} (hab : Le a b) (hbc : Le b c) :
    Le a c := fun k => Nat.le_trans (hab k) (hbc k)

/-- Threshold validity, general `r` with `3r ≤ n`: a shifted family with
no 3-matching contains no `e ≥ τ`. The three residue sets lie below `e`,
hence in `F`, and are pairwise disjoint. -/
theorem threshold_forbidden {r n : Nat} {F : Edge r → Prop} {e : Edge r}
    (hn : 3 * r ≤ n) (hs : Shifted n F) (hm : NoThree F)
    (he : Le tau e) (hFe : F e) : False := by
  have h0 : F (residue 0 : Edge r) :=
    hs hFe (valid_residue (by omega) hn)
      (le_trans' (le_residue_tau (by omega)) he)
  have h1 : F (residue 1 : Edge r) :=
    hs hFe (valid_residue (by omega) hn)
      (le_trans' (le_residue_tau (by omega)) he)
  have h2 : F (residue 2 : Edge r) :=
    hs hFe (valid_residue (by omega) hn)
      (le_trans' (le_residue_tau (by omega)) he)
  exact hm h0 h1 h2
    (apart_residue (by omega) (by omega) (by omega))
    (apart_residue (by omega) (by omega) (by omega))
    (apart_residue (by omega) (by omega) (by omega))

theorem threshold_ind_zero {r n : Nat} {F : Edge r → Prop} {e : Edge r}
    (hn : 3 * r ≤ n) (hs : Shifted n F) (hm : NoThree F)
    (he : Le tau e) : ind F e = 0 := by
  apply ind_of_not_mem
  intro hFe
  exact threshold_forbidden hn hs hm he hFe

/-! ## Shift, matching and pair rows -/

/-- Shift row validity: `u ≤ v` componentwise, `u` valid, `F` shifted
gives `x_v ≤ x_u`, i.e. `x_v - x_u ≤ 0`. -/
theorem shift_row {r n : Nat} {F : Edge r → Prop} {u v : Edge r}
    (hs : Shifted n F) (hu : Valid n u) (hle : Le u v) :
    ind F v - ind F u ≤ 0 := by
  by_cases hv : F v
  · rw [ind_of_mem hv, ind_of_mem (hs hv hu hle)]
    omega
  · rw [ind_of_not_mem hv]
    have := (ind_bounds F u).1
    omega

/-- Matching row validity: pairwise disjoint `a, b, c` give
`x_a + x_b + x_c ≤ 2` in a no-3-matching family. -/
theorem matching_row {r : Nat} {F : Edge r → Prop} {a b c : Edge r}
    (hm : NoThree F) (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c) :
    ind F a + ind F b + ind F c ≤ 2 := by
  by_cases ha : F a <;> by_cases hb : F b <;> by_cases hc : F c
  · exact (hm ha hb hc hab hac hbc).elim
  all_goals
    simp [ind, ha, hb, hc]

/-- The pair inequality, witness-carrying form: if `e` dominates two
valid pairwise-disjoint sets `a, b`, both disjoint from valid `c`, then
in a shifted no-3-matching family `x_e + x_c ≤ 1`. (If `e, c ∈ F` then
shifting puts `a, b ∈ F`, a 3-matching with `c`.) This is the validity
content of the canonical pair rows `x_{β(c)} + x_c ≤ 1`; a certificate
row carrying explicit witnesses `a, b` needs no `β(c)` characterisation. -/
theorem pair_row {r n : Nat} {F : Edge r → Prop} {e c a b : Edge r}
    (hs : Shifted n F) (hm : NoThree F)
    (ha : Valid n a) (hb : Valid n b)
    (hae : Le a e) (hbe : Le b e)
    (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c) :
    ind F e + ind F c ≤ 1 := by
  by_cases he : F e <;> by_cases hc : F c
  · exact (hm (hs he ha hae) (hs he hb hbe) hc hab hac hbc).elim
  all_goals
    simp [ind, he, hc]

/-- `e` dominates a disjoint pair avoiding `c` (the hypothesis a
canonical pair row must discharge, with witnesses). -/
def DominatesPair {r n : Nat} (e c : Edge r) : Prop :=
  ∃ a b : Edge r, Valid n a ∧ Valid n b ∧ Le a e ∧ Le b e ∧
    Apart a b ∧ Apart a c ∧ Apart b c

theorem pair_row_of_dominates {r n : Nat} {F : Edge r → Prop} {e c : Edge r}
    (hs : Shifted n F) (hm : NoThree F) (h : DominatesPair (n := n) e c) :
    ind F e + ind F c ≤ 1 := by
  obtain ⟨a, b, ha, hb, hae, hbe, hab, hac, hbc⟩ := h
  exact pair_row hs hm ha hb hae hbe hab hac hbc

/-- Monotonicity in `e`: pair rows for `β` lift to any `e ≥ β` by
shifting (this is why canonical rows suffice given shift rows). -/
theorem dominatesPair_mono {r n : Nat} {β e c : Edge r}
    (hβe : Le β e) (h : DominatesPair (n := n) β c) :
    DominatesPair (n := n) e c := by
  obtain ⟨a, b, ha, hb, haβ, hbβ, hab, hac, hbc⟩ := h
  exact ⟨a, b, ha, hb, le_trans' haβ hβe, le_trans' hbβ hβe, hab, hac, hbc⟩

/-! ## Exact integer finite sums over lists (core Lean, no Mathlib) -/

/-- Sum of a list of exact integers. -/
def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

theorem sumI_nil : sumI [] = 0 := rfl

theorem sumI_cons (x : Int) (xs : List Int) :
    sumI (x :: xs) = x + sumI xs := rfl

theorem sumI_map_congr {α : Type} {f g : α → Int} {l : List α}
    (h : ∀ i ∈ l, f i = g i) :
    sumI (l.map f) = sumI (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      rw [h a (by simp), ih (fun i hi => h i (List.mem_cons_of_mem a hi))]

theorem sumI_map_add {α : Type} (f g : α → Int) (l : List α) :
    sumI (l.map fun i => f i + g i) =
      sumI (l.map f) + sumI (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      omega

theorem sumI_map_mul_left {α : Type} (c : Int) (f : α → Int) (l : List α) :
    c * sumI (l.map f) = sumI (l.map fun i => c * f i) := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      rw [Int.mul_add, ih]

theorem sumI_map_mul_right {α : Type} (c : Int) (f : α → Int) (l : List α) :
    sumI (l.map f) * c = sumI (l.map fun i => f i * c) := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      rw [Int.add_mul, ih]

theorem sumI_map_le {α : Type} {f g : α → Int} {l : List α}
    (h : ∀ i ∈ l, f i ≤ g i) :
    sumI (l.map f) ≤ sumI (l.map g) := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      have ha := h a (by simp)
      have hl := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
      omega

theorem sumI_map_zero {α : Type} (l : List α) :
    sumI (l.map fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      omega

/-- Finite-sum interchange (Fubini for lists), exact integers. -/
theorem sumI_interchange {α β : Type} (g : α → β → Int)
    (rows : List α) (vars : List β) :
    sumI (rows.map fun r => sumI (vars.map fun e => g r e)) =
      sumI (vars.map fun e => sumI (rows.map fun r => g r e)) := by
  induction rows with
  | nil =>
      simp only [List.map_nil, sumI_nil]
      exact (sumI_map_zero vars).symm
  | cons r rows ih =>
      simp only [List.map_cons, sumI_cons]
      rw [ih, ← sumI_map_add]

/-- One variable's slack step: `(D - A) * x ≤ max 0 (D - A)` for
`0 ≤ x ≤ 1`. -/
theorem slack_step {D A x : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (D - A) * x ≤ max 0 (D - A) := by
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl <;> omega

theorem sumI_map_neg {α : Type} (f : α → Int) (l : List α) :
    sumI (l.map fun i => -f i) = -sumI (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, sumI_cons]
      omega

theorem sumI_map_sub {α : Type} (f g : α → Int) (l : List α) :
    sumI (l.map fun i => f i - g i) =
      sumI (l.map f) - sumI (l.map g) := by
  have h : (fun i => f i - g i) = (fun i => f i + -g i) := by
    funext i
    omega
  rw [h, sumI_map_add, sumI_map_neg]
  omega

/-! ## Dual rows and exact aggregation -/

/-- A weighted dual row: exact integer weight, right-hand side, and
coefficient function over the variable type `α`. -/
structure Row (α : Type) where
  weight : Int
  rhs : Int
  coeff : α → Int

/-- Left-hand side of a row at assignment `x`, summed over `vars`. -/
def rowLHS {α : Type} (x : α → Int) (row : Row α) (vars : List α) : Int :=
  sumI (vars.map fun e => row.coeff e * x e)

/-- Aggregated coefficient `A_e = ∑_rows w_row * coeff_row e`. -/
def acoef {α : Type} (rows : List (Row α)) (e : α) : Int :=
  sumI (rows.map fun row => row.weight * row.coeff e)

/-- Weighted right-hand side sum `R = ∑_rows w_row * rhs_row`. -/
def rhsSum {α : Type} (rows : List (Row α)) : Int :=
  sumI (rows.map fun row => row.weight * row.rhs)

/-- Dual aggregation: nonnegative weights on rows valid at `x` give
`∑_e A_e x_e ≤ R`. This is finite-sum interchange plus termwise
`w * LHS ≤ w * rhs`; exact integers throughout. -/
theorem aggregate {α : Type} {x : α → Int} {vars : List α}
    {rows : List (Row α)}
    (hw : ∀ row ∈ rows, 0 ≤ row.weight)
    (hvalid : ∀ row ∈ rows, rowLHS x row vars ≤ row.rhs) :
    sumI (vars.map fun e => acoef rows e * x e) ≤ rhsSum rows := by
  have step1 :
      sumI (vars.map fun e => acoef rows e * x e) =
        sumI (rows.map fun row => row.weight * rowLHS x row vars) := by
    rw [sumI_map_congr (l := vars)
      (f := fun e => acoef rows e * x e)
      (g := fun e => sumI (rows.map fun row =>
        (row.weight * row.coeff e) * x e))
      (fun e _ => by unfold acoef; exact sumI_map_mul_right (x e) _ rows)]
    rw [← sumI_interchange (fun row e => (row.weight * row.coeff e) * x e)
      rows vars]
    apply sumI_map_congr
    intro row _
    rw [sumI_map_congr (l := vars)
      (f := fun e => (row.weight * row.coeff e) * x e)
      (g := fun e => row.weight * (row.coeff e * x e))
      (fun e _ => Int.mul_assoc _ _ _)]
    exact (sumI_map_mul_left row.weight _ vars).symm
  rw [step1]
  apply sumI_map_le
  intro row hrow
  exact Int.mul_le_mul_of_nonneg_left (hvalid row hrow) (hw row hrow)

/-! ## Checker soundness -/

/-- Slack sum `∑_{e ∈ vars, thr e = false} max 0 (D - A_e)`. Threshold
variables contribute `0` because their indicator vanishes. -/
def slackSum {α : Type} (D : Int) (rows : List (Row α)) (vars : List α)
    (thr : α → Bool) : Int :=
  sumI (vars.map fun e => if thr e then 0 else max 0 (D - acoef rows e))

/-- The exact integer dual bound `B = R + slack`. -/
def boundB {α : Type} (D : Int) (rows : List (Row α)) (vars : List α)
    (thr : α → Bool) : Int :=
  rhsSum rows + slackSum D rows vars thr

/-- Certificate lemma: `D * ∑_e x_e ≤ B` for any `0 ≤ x ≤ 1` vanishing
on threshold variables, given nonnegative weights on valid rows. -/
theorem checker_sound {α : Type} {x : α → Int} {vars : List α}
    {rows : List (Row α)} {D : Int} {thr : α → Bool}
    (hx : ∀ e ∈ vars, 0 ≤ x e ∧ x e ≤ 1)
    (hthr : ∀ e ∈ vars, thr e = true → x e = 0)
    (hw : ∀ row ∈ rows, 0 ≤ row.weight)
    (hvalid : ∀ row ∈ rows, rowLHS x row vars ≤ row.rhs) :
    D * sumI (vars.map x) ≤ boundB D rows vars thr := by
  have hsplit :
      D * sumI (vars.map x) =
        sumI (vars.map fun e => acoef rows e * x e) +
          sumI (vars.map fun e => (D - acoef rows e) * x e) := by
    rw [sumI_map_mul_left D x vars, ← sumI_map_add]
    apply sumI_map_congr
    intro e _
    rw [Int.sub_mul]
    omega
  have hslack :
      sumI (vars.map fun e => (D - acoef rows e) * x e) ≤
        slackSum D rows vars thr := by
    apply sumI_map_le
    intro e he
    by_cases h : thr e = true
    · simp only [h, ite_true]
      rw [hthr e he h]
      simp
    · have hfalse : thr e = false := by
        cases hte : thr e with
        | true => exact absurd hte h
        | false => rfl
      simp only [hfalse, Bool.false_eq_true, ite_false]
      exact slack_step (hx e he).1 (hx e he).2
  unfold boundB
  rw [hsplit]
  have hagg := aggregate hw hvalid
  omega

/-- Checker conclusion at the r = 8 target: `B < D * 591262` with
`D > 0` forces `∑_e x_e ≤ 591261`. -/
theorem bound_of_checker {α : Type} {x : α → Int} {vars : List α}
    {rows : List (Row α)} {D : Int} {thr : α → Bool}
    (hD : 0 < D)
    (hx : ∀ e ∈ vars, 0 ≤ x e ∧ x e ≤ 1)
    (hthr : ∀ e ∈ vars, thr e = true → x e = 0)
    (hw : ∀ row ∈ rows, 0 ≤ row.weight)
    (hvalid : ∀ row ∈ rows, rowLHS x row vars ≤ row.rhs)
    (hB : boundB D rows vars thr < D * 591262) :
    sumI (vars.map x) ≤ 591261 := by
  have hcert := checker_sound (D := D) hx hthr hw hvalid
  exact Classical.byContradiction fun hnot => by
    have hge : (591262 : Int) ≤ sumI (vars.map x) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hD)
    omega

/-! ## Witness-carrying certificate rows at (8, 25) -/

/-- Kronecker delta on edges. -/
noncomputable def delta {r : Nat} (v e : Edge r) : Int :=
  if e = v then 1 else 0

/-- Summing a delta against `x` over a nodup list containing `v`
picks out `x v`. This is where nodup + membership of row endpoints
in the variable enumeration are consumed. -/
theorem sumI_delta {r : Nat} {V : List (Edge r)} (hV : V.Nodup)
    {v : Edge r} (hv : v ∈ V) (x : Edge r → Int) :
    sumI (V.map fun e => delta v e * x e) = x v := by
  induction V with
  | nil => exact absurd hv (by simp)
  | cons a V ih =>
      have hnd := List.nodup_cons.mp hV
      simp only [List.map_cons, sumI_cons]
      rcases List.mem_cons.mp hv with rfl | hvV
      · have htail :
            sumI (V.map fun e => delta v e * x e) = 0 := by
          rw [sumI_map_congr (l := V)
            (f := fun e => delta v e * x e) (g := fun _ => (0 : Int))
            (fun e he => by
              have hne : e ≠ v := fun h => hnd.1 (h ▸ he)
              simp [delta, hne])]
          exact sumI_map_zero V
        rw [htail]
        simp [delta]
      · have hne : a ≠ v := fun h => hnd.1 (h ▸ hvV)
        have hhead : delta v a * x a = 0 := by simp [delta, hne]
        rw [hhead, ih hnd.2 hvV]
        omega

/-- A certificate row with its validity witnesses bundled. Pair rows
carry the two disjoint sets `a, b` dominated by `e` and avoiding `c`;
no `β(c)` characterisation is assumed. Membership in the variable
list `V` is part of the row, so row validity needs only `V.Nodup`
besides shiftedness and no-3-matching. -/
inductive CertRow (V : List (Edge 8)) where
  | shift (u v : Edge 8) (w : Int) (hw : 0 ≤ w)
      (hu : Valid 25 u) (hv : Valid 25 v) (hle : Le u v)
      (huV : u ∈ V) (hvV : v ∈ V) : CertRow V
  | pair (e c a b : Edge 8) (w : Int) (hw : 0 ≤ w)
      (ha : Valid 25 a) (hb : Valid 25 b)
      (hae : Le a e) (hbe : Le b e)
      (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c)
      (heV : e ∈ V) (hcV : c ∈ V) : CertRow V
  | matching (a b c : Edge 8) (w : Int) (hw : 0 ≤ w)
      (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c)
      (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V) : CertRow V

/-- The dual row denoted by a certificate row. -/
noncomputable def CertRow.toRow {V : List (Edge 8)} : CertRow V → Row (Edge 8)
  | .shift u v w _ _ _ _ _ _ => ⟨w, 0, fun e => delta v e - delta u e⟩
  | .pair e c _ _ w _ _ _ _ _ _ _ _ _ _ =>
      ⟨w, 1, fun t => delta e t + delta c t⟩
  | .matching a b c w _ _ _ _ _ _ _ =>
      ⟨w, 2, fun t => delta a t + delta b t + delta c t⟩

theorem CertRow.weight_nonneg {V : List (Edge 8)} (cr : CertRow V) :
    0 ≤ cr.toRow.weight := by
  cases cr with
  | shift u v w hw hu hv hle huV hvV => exact hw
  | pair e c a b w hw ha hb hae hbe hab hac hbc heV hcV => exact hw
  | matching a b c w hw hab hac hbc haV hbV hcV => exact hw

/-- Every witness-carrying row is valid at the indicator of a shifted
no-3-matching family, over any nodup variable list `V`. -/
theorem CertRow.row_valid {V : List (Edge 8)} (hV : V.Nodup)
    {F : Edge 8 → Prop} (hs : Shifted 25 F) (hm : NoThree F)
    (cr : CertRow V) :
    rowLHS (ind F) cr.toRow V ≤ cr.toRow.rhs := by
  cases cr with
  | shift u v w hw hu hv hle huV hvV =>
      show sumI (V.map fun e => (delta v e - delta u e) * ind F e) ≤ 0
      rw [sumI_map_congr (l := V)
        (f := fun e => (delta v e - delta u e) * ind F e)
        (g := fun e => delta v e * ind F e - delta u e * ind F e)
        (fun e _ => Int.sub_mul _ _ _),
        sumI_map_sub, sumI_delta hV hvV, sumI_delta hV huV]
      exact shift_row hs hu hle
  | pair e c a b w hw ha hb hae hbe hab hac hbc heV hcV =>
      show sumI (V.map fun t => (delta e t + delta c t) * ind F t) ≤ 1
      rw [sumI_map_congr (l := V)
        (f := fun t => (delta e t + delta c t) * ind F t)
        (g := fun t => delta e t * ind F t + delta c t * ind F t)
        (fun t _ => Int.add_mul _ _ _),
        sumI_map_add, sumI_delta hV heV, sumI_delta hV hcV]
      exact pair_row hs hm ha hb hae hbe hab hac hbc
  | matching a b c w hw hab hac hbc haV hbV hcV =>
      show sumI (V.map fun t =>
        (delta a t + delta b t + delta c t) * ind F t) ≤ 2
      rw [sumI_map_congr (l := V)
        (f := fun t => (delta a t + delta b t + delta c t) * ind F t)
        (g := fun t => (delta a t * ind F t + delta b t * ind F t) +
          delta c t * ind F t)
        (fun t _ => by rw [Int.add_mul, Int.add_mul]),
        sumI_map_add, sumI_map_add,
        sumI_delta hV haV, sumI_delta hV hbV, sumI_delta hV hcV]
      exact matching_row hm hab hac hbc

/-! ## Composition: verifier soundness at (8, 25, 3) -/

/-- **Verifier soundness.** Let `F` be shifted with no 3-matching,
`V` a nodup list of 8-edges, `cert` a list of witness-carrying rows
over `V`, `thr` a threshold labelling sound in the sense
`thr e = true → e ≥ τ`, and `D > 0`. If the exact integer dual bound
satisfies `B < D * 591262`, then `∑_{e ∈ V} x_e ≤ 591261`.

Remaining to reach `f(25;8,3) ≤ 591261` unconditionally: shifting
existence, `V` enumerating all valid edges with
`∑_{e ∈ V} x_e = |F|`, translation of the stored 1,915,570-row
certificate into `CertRow` terms (pair witnesses included), and
kernel evaluation of `B`. See README for exact quantification. -/
theorem verifier_sound {F : Edge 8 → Prop} (hs : Shifted 25 F)
    (hm : NoThree F) {V : List (Edge 8)} (hV : V.Nodup)
    (cert : List (CertRow V)) {D : Int} (hD : 0 < D)
    {thr : Edge 8 → Bool}
    (hthr : ∀ e ∈ V, thr e = true → Le tau e)
    (hB : boundB D (cert.map CertRow.toRow) V thr < D * 591262) :
    sumI (V.map (ind F)) ≤ 591261 := by
  apply bound_of_checker hD (x := ind F) (vars := V)
    (rows := cert.map CertRow.toRow) (thr := thr)
  · intro e _
    exact ind_bounds F e
  · intro e he hte
    exact threshold_ind_zero (by omega) hs hm (hthr e he hte)
  · intro row hrow
    obtain ⟨cr, _, rfl⟩ := List.mem_map.mp hrow
    exact cr.weight_nonneg
  · intro row hrow
    obtain ⟨cr, _, rfl⟩ := List.mem_map.mp hrow
    exact cr.row_valid hV hs hm
  · exact hB

/-- Cardinality form, with the enumeration bridge as an explicit
hypothesis: if `∑_{e ∈ V} x_e = |F|` then `|F| ≤ 591261`. -/
theorem verifier_sound_card {F : Edge 8 → Prop} (hs : Shifted 25 F)
    (hm : NoThree F) {V : List (Edge 8)} (hV : V.Nodup)
    (cert : List (CertRow V)) {D : Int} (hD : 0 < D)
    {thr : Edge 8 → Bool}
    (hthr : ∀ e ∈ V, thr e = true → Le tau e)
    (hB : boundB D (cert.map CertRow.toRow) V thr < D * 591262)
    (cardF : Nat) (hcount : (cardF : Int) = sumI (V.map (ind F))) :
    cardF ≤ 591261 := by
  have h := verifier_sound hs hm hV cert hD hthr hB
  have h' : (cardF : Int) ≤ 591261 := by
    rw [hcount]
    exact h
  omega

/-! ## Numeric margin, scale, and boundary/falsifier controls -/

/-- The stored full certificate at `D = 2048` has
`B = 1210903022`, strictly between `D * 591261` and `D * 591262`,
margin exactly `1554` scaled units. In particular the same `B` does
NOT certify `≤ 591260` (falsifier control: target − 1 is rejected). -/
theorem numeric_margin :
    2048 * 591261 < 1210903022 ∧ 1210903022 < 2048 * 591262 ∧
    2048 * 591262 - 1210903022 = 1554 ∧
    ¬ (1210903022 < 2048 * 591261) := by
  omega

/-- Boundary: `B = D * 591262` would not suffice (strictness is
load-bearing); `B = D * 591262 - 1` would. -/
theorem boundary_strictness :
    ¬ ((2048 : Int) * 591262 < 2048 * 591262) ∧
    (2048 : Int) * 591262 - 1 < 2048 * 591262 := by
  omega

/-- Certificate scale, exact: row counts by kind, threshold variable
count, total sparse coefficient terms, and the naive
`#vars × #rows` cost that a sparse aggregation must avoid. -/
theorem cert_scale :
    1197723 + 670303 + 47544 = 1915570 ∧
    1081575 - 961400 = 120175 ∧
    2 * (1197723 + 670303) + 3 * 47544 = 3878684 ∧
    961400 * 1915570 = 1841628998000 := by
  decide

/-- Threshold boundary: `τ` itself is forbidden, but the residue set
`(1,4,…,22)` is not `≥ τ` (first coordinate `1 < 2`), so threshold
rows do not overreach. -/
theorem threshold_boundary :
    Le (tau : Edge 8) tau ∧ ¬ Le (tau : Edge 8) (residue 1) := by
  constructor
  · intro k
    exact Nat.le_refl _
  · intro h
    have h0 := h 0
    simp only [tau, residue] at h0
    omega

/-- Slack boundary: equality in `slack_step` at `x = 1`, `D - A > 0`;
strict slack at `x = 0`. -/
theorem slack_boundary :
    ((5 : Int) - 0) * 1 = max 0 (5 - 0) ∧
    ((5 : Int) - 0) * 0 < max 0 (5 - 0) := by
  decide

#print axioms threshold_forbidden
#print axioms shift_row
#print axioms matching_row
#print axioms pair_row
#print axioms aggregate
#print axioms checker_sound
#print axioms bound_of_checker
#print axioms CertRow.row_valid
#print axioms verifier_sound
#print axioms verifier_sound_card
#print axioms numeric_margin
#print axioms cert_scale

end ProofAtlas500.MatchingR8Verifier
