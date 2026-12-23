/-!
Atlas #339: Erdős matching (r, n, k) = (8, 25, 3) — Lean verifier soundness.

Core Lean only (no Mathlib), exact integers, no native decision procedure.

What is proved here, end to end, for a left-shifted family `F` of 8-sets in
`[25] = {0, …, 24}` with no three pairwise disjoint members:

* (S) shift rows are valid: `x_hi ≤ x_lo` when `lo ≤ hi` componentwise
  (this is the down-set / shifted hypothesis itself);
* (T) threshold: `x_e = 0` when `e ≥ τ = (2,5,8,11,14,17,20,23)`, because
  the three residue-class sets `(i, i+3, …, i+21)`, `i = 0, 1, 2`, are
  componentwise `≤ e`, hence in `F`, and pairwise disjoint;
* (P) pair rows are valid: `x_c + x_β ≤ 1` whenever there is a witness
  `α ≤ β` componentwise with `α, β, c` pairwise disjoint (the canonical
  row of `check_full.cpp` is `β = β(c)`, `α = α(c)` from the complement
  of `c`; any such witness pair certifies the row);
* (M) matching rows are valid: `x_a + x_b + x_c ≤ 2` for pairwise
  disjoint `a, b, c`;
* the certificate lemma (Bence–Muk arXiv:2612.17085 Lemma 4.3) in exact
  integers: for any list of weighted (S)/(P)/(M) rows whose support lies
  in a duplicate-free list `E` of edges, and any integer `D`,

    D * Σ_{e ∈ E} x_e ≤ R(w) + Σ_{e ∈ E} max(0, D - A_e(w)),

  where `A_e` is the weighted coefficient of `x_e` and `R` the weighted
  right-hand-side sum.  Hence a checker-accepted bound
  `R + Σ max(0, D - A_e) < D * 591262` with `D > 0` forces
  `Σ_{e ∈ E} x_e ≤ 591261` (`checker_bound`).

Also proved here: the canonical `β(c)` of the C++ checker always
carries its `α(c)` witness — `compList c` is the checker's complement
scan (filter of `range 25`), `compSeq c hc` its 17-term enumeration
(length, strict increase, disjointness from `c`, and coverage of
`[25]` all proved), and `canonical_pair_validRow_comp` /
`canonical_pair_valid_comp` give (P) for
`β(c) = betaOf (compSeq c hc)` for every valid `c`, unconditionally.
And the enumeration bridge `sum_E_eq_sum_All` /
`family_bound_of_complete`: for any duplicate-free `All` containing
every valid edge and duplicate-free `E ⊆ All` containing every valid
non-threshold edge, `Σ_{e∈E} x_e = Σ_{e∈All} x_e = |F|` (threshold
terms vanish), so a verified certificate bound gives `|F| ≤ 591261`
directly; the count `961,400` is not needed for that implication.

Also proved here: concrete enumeration completeness.  `combos k lo`
generates the increasing `k`-lists in `[lo, 25)` (`mem_combos`:
membership iff length + strict increase + bounds; `combos_nodup`);
`allEdges` is `combos 8 0` as edges and `eEdges` its non-threshold
sublist, with `mem_allEdges_iff : e ∈ allEdges ↔ Valid e` and
`mem_eEdges_iff : e ∈ eEdges ↔ Valid e ∧ NonThreshold e`, both
duplicate-free.  Hence `family_bound_concrete` needs no completeness
hypothesis, and canonical pair-row support in `eEdges` is exactly the
two non-thresholdness facts (`pair_row_support_eEdges`).  And the
mechanism bridge: shift-path telescoping / diamond rerouting
(`acoef_shiftPath`, `diamond_bound_invariant` — rerouting unit shift
flow around a coordinate diamond preserves `Acoef`, `Rhs`, hence `B`,
exactly: Lean soundness of `diamond.cpp` cycle cancellation) and
pair-star aggregation (`pair_star`).  Exact promotion test: both are
already in the (S)/(P) cone, so they compress/evaluate the
certificate but cannot strengthen the LP bound — promoted as kernel
mechanism, falsified as bound mechanism.

Also proved here: existence of a shifted maximizer, for general `r`
(adjacent compression `S_{i,i+1}`; `gshifted_maximizer`,
`gmatching_bound_general_r`, and at `(8,25)`
`family_bound_concrete_unshifted`, which drops the shifted hypothesis
entirely).  What is NOT proved here (the exact wall to a
Lean-unconditional `f(25;8,3) = 591261`): non-thresholdness of the
`β(c)` for pair rows actually used, and import + kernel evaluation of
the 1,915,570 certificate rows over the concrete `eEdges` giving
`B = 1210903022 < 2048 * 591262`.  Those inputs remain computational
+ written; every implication from them is Lean.

Also proved here: sparse-fold soundness (`sparseFun_eq_denseA`,
`boundExpr_eq_sparseBoundExpr`): the computable point-update fold of
each row's ≤3 terms equals the dense `Acoef`/`boundExpr` exactly
(3,878,684 touches at the stored census vs 1,841,628,998,000 dense
operations).  Implication/core only — it does not discharge
`StoredOK` or kernel-evaluate `B`.
-/
namespace ProofAtlas500.MatchingR8Verifier

/-- An 8-set in `[25]`, as its increasing enumeration. -/
abbrev Edge := Fin 8 → Nat

/-- Valid edge: entries in `[25]`, strictly increasing. -/
def Valid (a : Edge) : Prop :=
  (∀ k, a k < 25) ∧ (∀ k l, k.val < l.val → a k < a l)

/-- Left-shifted (down-set): componentwise smaller valid edges are in `F`. -/
def Shifted (F : Edge → Prop) : Prop :=
  ∀ {a b : Edge}, F a → Valid b → (∀ k, b k ≤ a k) → F b

/-- Pairwise disjoint edges. -/
def Apart (a b : Edge) : Prop :=
  ∀ k l, a k ≠ b l

/-- No three pairwise disjoint members. -/
def NoThree (F : Edge → Prop) : Prop :=
  ∀ {a b c : Edge}, F a → F b → F c →
    Apart a b → Apart a c → Apart b c → False

/-- Indicator of `F`, as an exact integer. -/
noncomputable def ind (F : Edge → Prop) (e : Edge) : Int :=
  @ite Int (F e) (Classical.propDecidable _) 1 0

theorem ind_eq_one {F : Edge → Prop} {e : Edge} (h : F e) : ind F e = 1 := by
  unfold ind
  split
  · rfl
  · contradiction

theorem ind_eq_zero {F : Edge → Prop} {e : Edge} (h : ¬ F e) : ind F e = 0 := by
  unfold ind
  split
  · contradiction
  · rfl

theorem ind_cases (F : Edge → Prop) (e : Edge) :
    ind F e = 0 ∨ ind F e = 1 := by
  by_cases h : F e
  · exact Or.inr (ind_eq_one h)
  · exact Or.inl (ind_eq_zero h)

theorem mem_of_ind_eq_one {F : Edge → Prop} {e : Edge} (h : ind F e = 1) : F e := by
  by_cases hF : F e
  · exact hF
  · rw [ind_eq_zero hF] at h
    omega

/-! ## Row validity: (S), (T), (P), (M) -/

/-- (S) Shift row: `x_hi ≤ x_lo` for `lo ≤ hi` componentwise. -/
theorem shift_valid {F : Edge → Prop} (hs : Shifted F)
    {hi lo : Edge} (hlo : Valid lo) (hle : ∀ k, lo k ≤ hi k) :
    ind F hi ≤ ind F lo := by
  by_cases h : F hi
  · rw [ind_eq_one h, ind_eq_one (hs h hlo hle)]
    exact Int.le_refl 1
  · rw [ind_eq_zero h]
    rcases ind_cases F lo with h0 | h1 <;> omega

/-- The threshold edge `τ = (2,5,8,11,14,17,20,23)`. -/
def tau : Edge := fun k => 3 * k.val + 2

/-- Residue-class edges `(i, i+3, …, i+21)` for `i = 0, 1, 2`. -/
def residue (i : Nat) : Edge := fun k => 3 * k.val + i

theorem residue_valid {i : Nat} (hi : i ≤ 2) : Valid (residue i) := by
  constructor
  · intro k
    have hk := k.isLt
    unfold residue
    omega
  · intro k l h
    unfold residue
    omega

theorem residue_le_tau {i : Nat} (hi : i ≤ 2) (k : Fin 8) :
    residue i k ≤ tau k := by
  unfold residue tau
  omega

theorem residue_apart {i j : Nat} (hij : i ≠ j) (hi : i ≤ 2) (hj : j ≤ 2) :
    Apart (residue i) (residue j) := by
  intro k l h
  unfold residue at h
  omega

/-- (T) Threshold: no member dominates `τ`. -/
theorem threshold_valid {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {e : Edge} (he : ∀ k, tau k ≤ e k) : ¬ F e := by
  intro hFe
  have h0 : F (residue 0) :=
    hs hFe (residue_valid (by omega)) (fun k =>
      Nat.le_trans (residue_le_tau (by omega) k) (he k))
  have h1 : F (residue 1) :=
    hs hFe (residue_valid (by omega)) (fun k =>
      Nat.le_trans (residue_le_tau (by omega) k) (he k))
  have h2 : F (residue 2) :=
    hs hFe (residue_valid (by omega)) (fun k =>
      Nat.le_trans (residue_le_tau (by omega) k) (he k))
  exact hm h0 h1 h2
    (residue_apart (by omega) (by omega) (by omega))
    (residue_apart (by omega) (by omega) (by omega))
    (residue_apart (by omega) (by omega) (by omega))

/-- (P) Pair row: `x_c + x_β ≤ 1` given a witness `α ≤ β` with
`α, β, c` pairwise disjoint.  This is exactly the data the canonical
complement construction `α(c), β(c)` supplies. -/
theorem pair_valid {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {c β α : Edge} (hα : Valid α) (hle : ∀ k, α k ≤ β k)
    (hαβ : Apart α β) (hαc : Apart α c) (hβc : Apart β c) :
    ind F c + ind F β ≤ 1 := by
  by_cases hc : F c
  · by_cases hβ : F β
    · exact absurd (hm (hs hβ hα hle) hβ hc hαβ hαc hβc) (by simp)
    · rw [ind_eq_one hc, ind_eq_zero hβ]
      omega
  · rw [ind_eq_zero hc]
    rcases ind_cases F β with h0 | h1 <;> omega

/-- (M) Matching row: `x_a + x_b + x_c ≤ 2` for pairwise disjoint edges. -/
theorem matching_valid {F : Edge → Prop} (hm : NoThree F)
    {a b c : Edge} (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c) :
    ind F a + ind F b + ind F c ≤ 2 := by
  have hnot : ¬ (ind F a = 1 ∧ ind F b = 1 ∧ ind F c = 1) := by
    rintro ⟨ha, hb, hc⟩
    exact hm (mem_of_ind_eq_one ha) (mem_of_ind_eq_one hb)
      (mem_of_ind_eq_one hc) hab hac hbc
  rcases ind_cases F a with h | h <;> rcases ind_cases F b with h' | h' <;>
    rcases ind_cases F c with h'' | h'' <;> omega

/-! ## Certificate rows -/

/-- A weighted-row kind of the full certificate.  Pair rows carry their
witness `α` explicitly. -/
inductive Row where
  | shift (hi lo : Edge)
  | pair (c β α : Edge)
  | matching (a b c : Edge)

/-- Point mass at edge `a`, evaluated at `e`. -/
noncomputable def pt (a e : Edge) : Int :=
  @ite Int (e = a) (Classical.propDecidable _) 1 0

theorem pt_self (a : Edge) : pt a a = 1 := by
  unfold pt
  split
  · rfl
  · contradiction

theorem pt_of_ne {a e : Edge} (h : e ≠ a) : pt a e = 0 := by
  unfold pt
  split
  · contradiction
  · rfl

/-- Coefficient of `x_e` in a row, as an exact integer. -/
noncomputable def coeff (r : Row) (e : Edge) : Int :=
  match r with
  | .shift hi lo => pt hi e - pt lo e
  | .pair c β _ => pt c e + pt β e
  | .matching a b c => pt a e + pt b e + pt c e

/-- Right-hand side of a row. -/
def rhs (r : Row) : Int :=
  match r with
  | .shift _ _ => 0
  | .pair _ _ _ => 1
  | .matching _ _ _ => 2

/-- The combinatorial conditions a checker must verify for a row. -/
def ValidRow : Row → Prop
  | .shift hi lo => Valid lo ∧ ∀ k, lo k ≤ hi k
  | .pair c β α =>
      Valid α ∧ (∀ k, α k ≤ β k) ∧ Apart α β ∧ Apart α c ∧ Apart β c
  | .matching a b c => Apart a b ∧ Apart a c ∧ Apart b c

/-- The support edges of a row all lie in the variable list `E`. -/
def SupportIn (r : Row) (E : List Edge) : Prop :=
  match r with
  | .shift hi lo => hi ∈ E ∧ lo ∈ E
  | .pair c β _ => c ∈ E ∧ β ∈ E
  | .matching a b c => a ∈ E ∧ b ∈ E ∧ c ∈ E

/-! ## Exact-integer list-sum helpers (core Lean) -/

theorem sum_congr {ι : Type} {E : List ι} {f g : ι → Int}
    (h : ∀ e ∈ E, f e = g e) : (E.map f).sum = (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h e (by simp), ih (fun u hu => h u (List.mem_cons_of_mem e hu))]

theorem sum_le_sum {ι : Type} {E : List ι} {f g : ι → Int}
    (h : ∀ e ∈ E, f e ≤ g e) : (E.map f).sum ≤ (E.map g).sum := by
  induction E with
  | nil => exact Int.le_refl 0
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := h e (by simp)
      have h2 := ih (fun u hu => h u (List.mem_cons_of_mem e hu))
      omega

theorem sum_add {ι : Type} (E : List ι) (f g : ι → Int) :
    (E.map fun e => f e + g e).sum = (E.map f).sum + (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      omega

theorem sum_sub {ι : Type} (E : List ι) (f g : ι → Int) :
    (E.map fun e => f e - g e).sum = (E.map f).sum - (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      omega

theorem sum_const_mul {ι : Type} (E : List ι) (c : Int) (f : ι → Int) :
    (E.map fun e => c * f e).sum = c * (E.map f).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Int.mul_add]

theorem sum_zero {ι : Type} (E : List ι) :
    (E.map fun _ => (0 : Int)).sum = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [ih]

/-- Summing a point mass over a duplicate-free list picks out its value. -/
theorem sum_point {E : List Edge} (hE : E.Nodup) {a : Edge} (ha : a ∈ E)
    (x : Edge → Int) :
    (E.map fun e => pt a e * x e).sum = x a := by
  induction E with
  | nil => simp at ha
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [List.nodup_cons] at hE
      by_cases he : e = a
      · subst he
        have htail : (E.map fun u => pt e u * x u).sum = 0 := by
          have hzero : (E.map fun u => pt e u * x u).sum
              = (E.map fun _ => (0 : Int)).sum := by
            apply sum_congr
            intro u hu
            have hne : u ≠ e := fun h => hE.1 (h ▸ hu)
            rw [pt_of_ne hne]
            simp
          rw [hzero]
          exact sum_zero E
        rw [pt_self, htail]
        simp
      · have haE : a ∈ E := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h.symm he
          · exact h
        rw [pt_of_ne he, ih hE.2 haE]
        simp

/-- Every valid row, summed against the indicator over its support list,
is at most its right-hand side. -/
theorem row_sum_le {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {E : List Edge} (hE : E.Nodup) {r : Row} (hr : ValidRow r)
    (hsup : SupportIn r E) :
    (E.map fun e => coeff r e * ind F e).sum ≤ rhs r := by
  cases r with
  | shift hi lo =>
      obtain ⟨hlo, hle⟩ := hr
      obtain ⟨hhiE, hloE⟩ := hsup
      have hsum : (E.map fun e => coeff (.shift hi lo) e * ind F e).sum
          = ind F hi - ind F lo := by
        have hpt : ∀ e ∈ E, coeff (.shift hi lo) e * ind F e
            = pt hi e * ind F e - pt lo e * ind F e := by
          intro e _
          show (pt hi e - pt lo e) * ind F e = _
          rw [Int.sub_mul]
        rw [sum_congr hpt, sum_sub, sum_point hE hhiE, sum_point hE hloE]
      rw [hsum]
      have hle' := shift_valid hs hlo hle
      show ind F hi - ind F lo ≤ (0 : Int)
      have hsub := Int.sub_le_sub_right hle' (ind F lo)
      simpa using hsub
  | pair c β α =>
      obtain ⟨hα, hle, hαβ, hαc, hβc⟩ := hr
      obtain ⟨hcE, hβE⟩ := hsup
      have hsum : (E.map fun e => coeff (.pair c β α) e * ind F e).sum
          = ind F c + ind F β := by
        have hpt : ∀ e ∈ E, coeff (.pair c β α) e * ind F e
            = pt c e * ind F e + pt β e * ind F e := by
          intro e _
          show (pt c e + pt β e) * ind F e = _
          rw [Int.add_mul]
        rw [sum_congr hpt, sum_add, sum_point hE hcE, sum_point hE hβE]
      rw [hsum]
      have hle' := pair_valid hs hm hα hle hαβ hαc hβc
      show ind F c + ind F β ≤ (1 : Int)
      omega
  | matching a b c =>
      obtain ⟨hab, hac, hbc⟩ := hr
      obtain ⟨haE, hbE, hcE⟩ := hsup
      have hsum : (E.map fun e => coeff (.matching a b c) e * ind F e).sum
          = ind F a + ind F b + ind F c := by
        have hpt : ∀ e ∈ E, coeff (.matching a b c) e * ind F e
            = (pt a e * ind F e + pt b e * ind F e)
              + pt c e * ind F e := by
          intro e _
          show (pt a e + pt b e + pt c e) * ind F e = _
          rw [Int.add_mul, Int.add_mul]
        rw [sum_congr hpt, sum_add, sum_add, sum_point hE haE,
          sum_point hE hbE, sum_point hE hcE]
      rw [hsum]
      have hle' := matching_valid hm hab hac hbc
      show ind F a + ind F b + ind F c ≤ (2 : Int)
      omega

/-! ## The certificate lemma -/

/-- Weighted coefficient `A_e(w)` of `x_e`. -/
noncomputable def Acoef (rows : List (Row × Nat)) (e : Edge) : Int :=
  (rows.map fun r => (r.2 : Int) * coeff r.1 e).sum

/-- Weighted right-hand side `R(w)`. -/
def Rhs (rows : List (Row × Nat)) : Int :=
  (rows.map fun r => (r.2 : Int) * rhs r.1).sum

/-- Swapping the order of summation: `Σ_e A_e x_e = Σ_rows w Σ_e coeff x_e`. -/
theorem sum_Acoef_mul (E : List Edge) (rows : List (Row × Nat))
    (x : Edge → Int) :
    (E.map fun e => Acoef rows e * x e).sum
      = (rows.map fun r =>
          (r.2 : Int) * (E.map fun e => coeff r.1 e * x e).sum).sum := by
  induction rows with
  | nil =>
      have hzero : (E.map fun e => Acoef ([] : List (Row × Nat)) e * x e).sum
          = (E.map fun _ => (0 : Int)).sum := by
        apply sum_congr
        intro e _
        show (0 : Int) * x e = 0
        simp
      rw [hzero, sum_zero]
      rfl
  | cons r rows ih =>
      have hpt : ∀ e ∈ E, Acoef (r :: rows) e * x e
          = (r.2 : Int) * (coeff r.1 e * x e) + Acoef rows e * x e := by
        intro e _
        unfold Acoef
        simp only [List.map_cons, List.sum_cons]
        rw [Int.add_mul, Int.mul_assoc]
      rw [sum_congr hpt, sum_add, ih]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      rw [← sum_const_mul]

/-- Certificate lemma (exact integers): any nonnegative weights on valid
(S)/(P)/(M) rows supported in `E` bound `D * Σ_{e∈E} x_e`. -/
theorem certificate_lemma {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {E : List Edge} (hE : E.Nodup) (rows : List (Row × Nat))
    (hrows : ∀ r ∈ rows, ValidRow r.1 ∧ SupportIn r.1 E) (D : Int) :
    D * (E.map (ind F)).sum
      ≤ Rhs rows + (E.map fun e => max 0 (D - Acoef rows e)).sum := by
  -- Step 1: Σ_e A_e x_e ≤ R, row by row.
  have hAR : (E.map fun e => Acoef rows e * ind F e).sum ≤ Rhs rows := by
    rw [sum_Acoef_mul]
    unfold Rhs
    apply sum_le_sum
    intro r hr
    obtain ⟨hvalid, hsup⟩ := hrows r hr
    have hrow := row_sum_le hs hm hE hvalid hsup
    have hw : (0 : Int) ≤ (r.2 : Int) := Int.natCast_nonneg r.2
    exact Int.mul_le_mul_of_nonneg_left hrow hw
  -- Step 2: termwise D x_e ≤ A_e x_e + max(0, D - A_e).
  have hterm : ∀ e ∈ E, D * ind F e
      ≤ Acoef rows e * ind F e + max 0 (D - Acoef rows e) := by
    intro e _
    have hmax0 : (0 : Int) ≤ max 0 (D - Acoef rows e) := by omega
    have hmax1 : D - Acoef rows e ≤ max 0 (D - Acoef rows e) := by omega
    rcases ind_cases F e with h | h <;> rw [h] <;> simp <;> omega
  have hD : (E.map fun e => D * ind F e).sum
      ≤ (E.map fun e => Acoef rows e * ind F e
          + max 0 (D - Acoef rows e)).sum :=
    sum_le_sum hterm
  rw [sum_const_mul] at hD
  rw [sum_add] at hD
  omega

/-- Checker soundness at the r=8 target: a verified bound
`R + Σ max(0, D - A_e) < D * 591262` forces `Σ_{e∈E} x_e ≤ 591261`. -/
theorem checker_bound {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {E : List Edge} (hE : E.Nodup) (rows : List (Row × Nat))
    (hrows : ∀ r ∈ rows, ValidRow r.1 ∧ SupportIn r.1 E)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs rows + (E.map fun e => max 0 (D - Acoef rows e)).sum
      < D * 591262) :
    (E.map (ind F)).sum ≤ 591261 := by
  have hcert := certificate_lemma hs hm hE rows hrows D
  by_cases hgt : 591262 ≤ (E.map (ind F)).sum
  · have hmul : D * 591262 ≤ D * (E.map (ind F)).sum :=
      Int.mul_le_mul_of_nonneg_left hgt (Int.le_of_lt hD)
    have hle : D * 591262
        ≤ Rhs rows + (E.map fun e => max 0 (D - Acoef rows e)).sum :=
      Int.le_trans hmul hcert
    omega
  · omega

/-- The full certificate's scaled arithmetic, as checked computationally:
`B = 1210903022` at `D = 2048` lies strictly between `D*591261` and
`D*591262`, with margin 1554.  Feeding a row list with
`Rhs rows + Σ max(0, 2048 - A_e) = B` into `checker_bound` is the
remaining computational step. -/
theorem scaled_full_bound :
    2048 * 591261 < 1210903022 ∧ 1210903022 < 2048 * 591262 ∧
    2048 * 591262 - 1210903022 = 1554 := by
  omega

/-! ## Lower-bound shape: the 2-star has no 3-matching -/

/-- The 2-star: edges meeting `{0, 1}`, i.e. smallest entry `≤ 1`. -/
def Star (a : Edge) : Prop := a 0 ≤ 1

theorem star_no_three : NoThree Star := by
  intro a b c ha hb hc hab hac hbc
  have h1 : a 0 ≠ b 0 := hab 0 0
  have h2 : a 0 ≠ c 0 := hac 0 0
  have h3 : b 0 ≠ c 0 := hbc 0 0
  unfold Star at ha hb hc
  omega


/-! ## Canonical `β(c)`: complement enumeration and the `α(c)` witness

The C++ checker builds, for a pair row at `c`, the complement list
`s_0 < s_1 < … < s_16` of `c` in `[25]` (scanning `0, …, 24`) and takes
`β(c) = (s_1, s_3, …, s_15)`.  Below `compList c` is exactly that scan
(filter of `range 25`), `compSeq c hc` its enumeration, and
`alphaOf s = (s_0, s_2, …, s_14)`, `betaOf s = (s_1, s_3, …, s_15)`.
This discharges the pair-row witness hypothesis of `pair_valid` for the
canonical row of every valid `c`: no separate assumption that `β(c)`
carries an `α(c)` witness remains.  What remains computational is only
that the binary certificate's pair rows are these rows (row import /
kernel evaluation), and support `β(c) ∈ E` (non-thresholdness). -/

/-- `α(s) = (s_0, s_2, …, s_14)` for a 17-term sequence `s`. -/
def alphaOf (s : Fin 17 → Nat) : Edge :=
  fun k => s ⟨2 * k.val, by have hk := k.isLt; omega⟩

/-- `β(s) = (s_1, s_3, …, s_15)` for a 17-term sequence `s`. -/
def betaOf (s : Fin 17 → Nat) : Edge :=
  fun k => s ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩

theorem alphaOf_valid {s : Fin 17 → Nat} (hlt : ∀ i, s i < 25)
    (hmono : ∀ i j, i.val < j.val → s i < s j) : Valid (alphaOf s) := by
  constructor
  · intro k; exact hlt _
  · intro k l hkl
    exact hmono _ _ (show 2 * k.val < 2 * l.val by omega)

theorem betaOf_valid {s : Fin 17 → Nat} (hlt : ∀ i, s i < 25)
    (hmono : ∀ i j, i.val < j.val → s i < s j) : Valid (betaOf s) := by
  constructor
  · intro k; exact hlt _
  · intro k l hkl
    exact hmono _ _ (show 2 * k.val + 1 < 2 * l.val + 1 by omega)

theorem alphaOf_lt_betaOf {s : Fin 17 → Nat}
    (hmono : ∀ i j, i.val < j.val → s i < s j) (k : Fin 8) :
    alphaOf s k < betaOf s k :=
  hmono _ _ (show 2 * k.val < 2 * k.val + 1 by omega)

theorem apart_alphaOf_betaOf {s : Fin 17 → Nat}
    (hmono : ∀ i j, i.val < j.val → s i < s j) :
    Apart (alphaOf s) (betaOf s) := by
  intro k l h
  unfold alphaOf betaOf at h
  rcases Nat.lt_trichotomy (2 * k.val) (2 * l.val + 1) with hlt | heq | hgt
  · have hlt' := hmono ⟨2 * k.val, by have := k.isLt; omega⟩
      ⟨2 * l.val + 1, by have := l.isLt; omega⟩
      (show 2 * k.val < 2 * l.val + 1 by omega)
    omega
  · omega
  · have hgt' := hmono ⟨2 * l.val + 1, by have := l.isLt; omega⟩
      ⟨2 * k.val, by have := k.isLt; omega⟩
      (show 2 * l.val + 1 < 2 * k.val by omega)
    omega

/-- Canonical pair row is valid from the complement data alone:
`s` strictly increasing in `[25]` and disjoint from `c`. -/
theorem canonical_pair_validRow {c : Edge} {s : Fin 17 → Nat}
    (hlt : ∀ i, s i < 25)
    (hmono : ∀ i j, i.val < j.val → s i < s j)
    (hap : ∀ i k, s i ≠ c k) :
    ValidRow (.pair c (betaOf s) (alphaOf s)) := by
  refine ⟨alphaOf_valid hlt hmono,
    fun k => Nat.le_of_lt (alphaOf_lt_betaOf hmono k),
    apart_alphaOf_betaOf hmono, fun k l => hap _ l, fun k l => hap _ l⟩

theorem canonical_pair_valid {F : Edge → Prop} (hs : Shifted F)
    (hm : NoThree F) {c : Edge} {s : Fin 17 → Nat}
    (hlt : ∀ i, s i < 25)
    (hmono : ∀ i j, i.val < j.val → s i < s j)
    (hap : ∀ i k, s i ≠ c k) :
    ind F c + ind F (betaOf s) ≤ 1 := by
  obtain ⟨hα, hle, hαβ, hαc, hβc⟩ :=
    canonical_pair_validRow (c := c) hlt hmono hap
  exact pair_valid hs hm hα hle hαβ hαc hβc

/-! ### List helpers (core Lean) -/

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact h
  | cons a l ih =>
      rw [List.nodup_cons] at h
      by_cases hp : p a
      · simp only [List.filter_cons_of_pos hp, List.nodup_cons]
        exact ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, ih h.2⟩
      · simp only [List.filter_cons_of_neg hp]
        exact ih h.2

theorem filter_length_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h] <;> omega

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (h : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
      rw [List.nodup_cons] at h
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        have hab : a = b :=
          hinj a (by simp) b (List.mem_cons_of_mem a hb) hfb.symm
        exact h.1 (hab ▸ hb)
      · exact ih h.2 (fun x hx y hy =>
          hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

/-- The complement scan of the C++ checker: elements of `[25]` not in `c`,
in increasing order. -/
def compList (c : Edge) : List Nat :=
  (List.range 25).filter fun x => decide (∀ k, c k ≠ x)

/-- Elements of `[25]` that do lie in `c` (the complementary filter). -/
def inList (c : Edge) : List Nat :=
  (List.range 25).filter fun x => !decide (∀ k, c k ≠ x)

theorem inList_length {c : Edge} (hc : Valid c) :
    (inList c).length = 8 := by
  have hnodup_in : (inList c).Nodup :=
    nodup_filter _ List.nodup_range
  have hinj : ∀ a ∈ List.finRange 8, ∀ b ∈ List.finRange 8,
      c a = c b → a = b := by
    intro a _ b _ hab
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · have := hc.2 a b h; omega
    · exact h
    · have := hc.2 b a h; omega
  have hnodup_map : ((List.finRange 8).map c).Nodup :=
    nodup_map_inj (List.nodup_finRange 8) hinj
  have hsub1 : inList c ⊆ (List.finRange 8).map c := by
    intro x hx
    obtain ⟨hxrange, hxp⟩ := List.mem_filter.mp hx
    have hnex : ¬ ∀ k, c k ≠ x := by
      intro hall
      simp [hall] at hxp
    have hex : ∃ k, c k = x := by
      apply Classical.byContradiction
      intro hcon
      exact hnex (fun k hk => hcon ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := hex
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, hk⟩
  have hsub2 : (List.finRange 8).map c ⊆ inList c := by
    intro x hx
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hx
    apply List.mem_filter.mpr
    constructor
    · rw [List.mem_range]; rw [← hk]; exact hc.1 k
    · simp [← hk]
  have hle1 := hnodup_in.length_le_of_subset hsub1
  have hle2 := hnodup_map.length_le_of_subset hsub2
  simp at hle1 hle2
  omega

theorem compList_length {c : Edge} (hc : Valid c) :
    (compList c).length = 17 := by
  have hsum := filter_length_add
    (fun x => decide (∀ k, c k ≠ x)) (List.range 25)
  have hin := inList_length hc
  unfold inList at hin
  unfold compList
  simp only [List.length_range] at hsum
  omega

/-- The complement enumeration `s_0 < … < s_16` of a valid edge `c`. -/
def compSeq (c : Edge) (hc : Valid c) : Fin 17 → Nat :=
  fun i => (compList c).get ⟨i.val, by
    rw [compList_length hc]; exact i.isLt⟩

theorem compSeq_mem (c : Edge) (hc : Valid c) (i : Fin 17) :
    compSeq c hc i ∈ compList c :=
  List.get_mem _ _

theorem compSeq_lt (c : Edge) (hc : Valid c) (i : Fin 17) :
    compSeq c hc i < 25 := by
  have h := compSeq_mem c hc i
  unfold compList at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem compSeq_apart (c : Edge) (hc : Valid c) (i : Fin 17) (k : Fin 8) :
    compSeq c hc i ≠ c k := by
  have h := compSeq_mem c hc i
  unfold compList at h
  have hp := (List.mem_filter.mp h).2
  simp only [decide_eq_true_eq] at hp
  exact fun heq => hp k heq.symm

theorem compSeq_strict (c : Edge) (hc : Valid c) (i j : Fin 17)
    (hij : i.val < j.val) : compSeq c hc i < compSeq c hc j := by
  have hpair : List.Pairwise (· < ·) (compList c) := by
    unfold compList
    exact List.Pairwise.filter _ (by decide)
  have h := (List.pairwise_iff_getElem.mp hpair) i.val j.val
    (by rw [compList_length hc]; exact i.isLt)
    (by rw [compList_length hc]; exact j.isLt) hij
  simpa [compSeq] using h

/-- Coverage: every element of `[25]` is in `c` or in its complement
enumeration — `compSeq` really is the full complement, as in the checker. -/
theorem compSeq_coverage (c : Edge) (hc : Valid c) {x : Nat} (hx : x < 25) :
    (∃ k, c k = x) ∨ ∃ i, compSeq c hc i = x := by
  by_cases hex : ∃ k, c k = x
  · exact Or.inl hex
  · right
    have hxmem : x ∈ compList c := by
      unfold compList
      apply List.mem_filter.mpr
      constructor
      · exact List.mem_range.mpr hx
      · simp only [decide_eq_true_eq]
        intro k hk
        exact hex ⟨k, hk⟩
    obtain ⟨n, hn⟩ := List.mem_iff_get.mp hxmem
    refine ⟨⟨n.val, by rw [← compList_length hc]; exact n.isLt⟩, ?_⟩
    simpa [compSeq] using hn

/-- The canonical pair row of every valid `c`, with its `α(c)` witness,
is a valid certificate row.  This is the row `check_full.cpp` emits for
a pair record `(c, w)`, with `β = betaOf (compSeq c hc)`. -/
theorem canonical_pair_validRow_comp {c : Edge} (hc : Valid c) :
    ValidRow (.pair c (betaOf (compSeq c hc)) (alphaOf (compSeq c hc))) :=
  canonical_pair_validRow (compSeq_lt c hc) (compSeq_strict c hc)
    (compSeq_apart c hc)

theorem canonical_pair_valid_comp {F : Edge → Prop} (hs : Shifted F)
    (hm : NoThree F) {c : Edge} (hc : Valid c) :
    ind F c + ind F (betaOf (compSeq c hc)) ≤ 1 :=
  canonical_pair_valid hs hm (compSeq_lt c hc) (compSeq_strict c hc)
    (compSeq_apart c hc)

theorem beta_comp_valid {c : Edge} (hc : Valid c) :
    Valid (betaOf (compSeq c hc)) :=
  betaOf_valid (compSeq_lt c hc) (compSeq_strict c hc)

/-- A canonical pair row ready for `certificate_lemma`'s row hypothesis:
validity is unconditional; only support in `E` (i.e. `c` and `β(c)`
non-threshold, under `E` completeness) remains to be supplied. -/
theorem pair_row_of_comp_support {E : List Edge} {c : Edge} (hc : Valid c)
    (hcE : c ∈ E) (hβE : betaOf (compSeq c hc) ∈ E) :
    ValidRow (.pair c (betaOf (compSeq c hc)) (alphaOf (compSeq c hc)))
      ∧ SupportIn (.pair c (betaOf (compSeq c hc)) (alphaOf (compSeq c hc))) E :=
  ⟨canonical_pair_validRow_comp hc, hcE, hβE⟩

/-! ## Enumeration bridge: `Σ_{e ∈ E} x_e = |F|`

`All` is any duplicate-free list containing every valid edge (so
`Σ_{e ∈ All} x_e` is `|F|` for a family of valid edges), and `E` any
duplicate-free sublist containing every valid non-threshold edge.
Threshold terms vanish by `threshold_valid`, so the two sums agree —
the length `961,400` of the checker's `E` is not needed for the bound,
only for evaluating the certificate. -/

/-- Non-threshold edge: not componentwise `≥ τ`. -/
def NonThreshold (e : Edge) : Prop := ¬ ∀ k, tau k ≤ e k

/-- Summing over a duplicate-free list equals summing over a
duplicate-free sublist that contains every nonzero term. -/
theorem sum_eq_of_support {α : Type} {L E : List α} {f : α → Int}
    (hL : L.Nodup) (hE : E.Nodup) (hsub : ∀ e ∈ E, e ∈ L)
    (hnz : ∀ e ∈ L, f e ≠ 0 → e ∈ E) :
    (L.map f).sum = (E.map f).sum := by
  induction L generalizing E with
  | nil =>
      have hEnil : E = [] := by
        cases E with
        | nil => rfl
        | cons a E => exact absurd (hsub a (by simp)) (by simp)
      simp [hEnil]
  | cons a L ih =>
      rw [List.nodup_cons] at hL
      by_cases haE : a ∈ E
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem haE
        rw [List.nodup_append] at hE
        obtain ⟨hs, hat, hcross⟩ := hE
        rw [List.nodup_cons] at hat
        have ha_not : a ∉ s ++ t := by
          simp only [List.mem_append, not_or]
          constructor
          · intro hmem
            exact hcross a hmem a (by simp) rfl
          · exact hat.1
        have hE' : (s ++ t).Nodup := by
          rw [List.nodup_append]
          exact ⟨hs, hat.2, fun x hx y hy =>
            hcross x hx y (List.mem_cons_of_mem a hy)⟩
        have hsub' : ∀ e ∈ s ++ t, e ∈ L := by
          intro e he
          have heL : e ∈ a :: L := hsub e (by
            simp only [List.mem_append] at he ⊢
            rcases he with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem a h))
          rcases List.mem_cons.mp heL with h | h
          · subst h; exact absurd he ha_not
          · exact h
        have hnz' : ∀ e ∈ L, f e ≠ 0 → e ∈ s ++ t := by
          intro e he hf
          have heE := hnz e (List.mem_cons_of_mem a he) hf
          simp only [List.mem_append, List.mem_cons] at heE ⊢
          rcases heE with h | rfl | h
          · exact Or.inl h
          · exact absurd he hL.1
          · exact Or.inr h
        have ih' := ih hL.2 hE' hsub' hnz'
        simp only [List.map_cons, List.sum_cons, List.map_append,
          List.sum_append] at ih' ⊢
        omega
      · have hfa : f a = 0 := by
          apply Classical.byContradiction
          intro hf
          exact haE (hnz a (by simp) hf)
        have hsub' : ∀ e ∈ E, e ∈ L := by
          intro e he
          rcases List.mem_cons.mp (hsub e he) with h | h
          · subst h; exact absurd he haE
          · exact h
        have hnz' : ∀ e ∈ L, f e ≠ 0 → e ∈ E :=
          fun e he hf => hnz e (List.mem_cons_of_mem a he) hf
        simp [hfa, ih hL.2 hE hsub' hnz']

theorem sum_E_eq_sum_All {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    (hFvalid : ∀ e, F e → Valid e)
    {E All : List Edge} (hE : E.Nodup) (hAll : All.Nodup)
    (_hAllMem : ∀ e, Valid e → e ∈ All)
    (hEsub : ∀ e ∈ E, e ∈ All)
    (hEcomplete : ∀ e, Valid e → NonThreshold e → e ∈ E) :
    (E.map (ind F)).sum = (All.map (ind F)).sum := by
  symm
  apply sum_eq_of_support hAll hE hEsub
  intro e _ hne
  have hFe : F e := by
    apply Classical.byContradiction
    intro hcon
    exact hne (ind_eq_zero hcon)
  exact hEcomplete e (hFvalid e hFe)
    (fun hthr => threshold_valid hs hm hthr hFe)

/-- Final assembly modulo the remaining inputs: shifted `F` (compression),
`E`/`All` completeness as above, a valid supported row list, and the
verified bound `< D * 591262` (kernel evaluation of the certificate)
give `|F| = Σ_{e ∈ All} x_e ≤ 591261`. -/
theorem family_bound_of_complete {F : Edge → Prop} (hs : Shifted F)
    (hm : NoThree F) (hFvalid : ∀ e, F e → Valid e)
    {E All : List Edge} (hE : E.Nodup) (hAll : All.Nodup)
    (hAllMem : ∀ e, Valid e → e ∈ All)
    (hEsub : ∀ e ∈ E, e ∈ All)
    (hEcomplete : ∀ e, Valid e → NonThreshold e → e ∈ E)
    (rows : List (Row × Nat))
    (hrows : ∀ r ∈ rows, ValidRow r.1 ∧ SupportIn r.1 E)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs rows + (E.map fun e => max 0 (D - Acoef rows e)).sum
      < D * 591262) :
    (All.map (ind F)).sum ≤ 591261 := by
  rw [← sum_E_eq_sum_All hs hm hFvalid hE hAll hAllMem hEsub hEcomplete]
  exact checker_bound hs hm hE rows hrows hD hbound

/-! ## Controls -/

/-- Concrete pair-row control: `c = (0,2,4,6,8,10,12,14)`, whose complement
in `[25]` begins `1,3,5,7,9,11,13,15,16,17,…`, so the canonical witnesses
are `α = (1,5,9,13,16,18,20,22)`, `β = (3,7,11,15,17,19,21,23)`. -/
def ctrlC : Edge := fun k => 2 * k.val
def ctrlα : Edge := fun k =>
  match k.val with
  | 0 => 1 | 1 => 5 | 2 => 9 | 3 => 13 | 4 => 16 | 5 => 18 | 6 => 20 | _ => 22
def ctrlβ : Edge := fun k =>
  match k.val with
  | 0 => 3 | 1 => 7 | 2 => 11 | 3 => 15 | 4 => 17 | 5 => 19 | 6 => 21 | _ => 23

theorem ctrl_pair_row_valid : ValidRow (.pair ctrlC ctrlβ ctrlα) := by
  unfold ValidRow Valid Apart ctrlC ctrlα ctrlβ
  decide

/-- Falsifier control: a pair row whose `β` meets `c` is not valid, so the
checker conditions cannot be dropped. -/
theorem ctrl_pair_row_invalid : ¬ ValidRow (.pair ctrlC ctrlC ctrlα) := by
  intro h
  obtain ⟨_, _, _, _, hβc⟩ := h
  exact hβc 0 0 rfl

/-- Boundary control: `τ` itself is threshold-forbidden in any shifted
no-3-matching family, while `residue 1` lies strictly below `τ`. -/
theorem ctrl_threshold_boundary {F : Edge → Prop} (hs : Shifted F)
    (hm : NoThree F) : ¬ F tau ∧ residue 1 0 < tau 0 := by
  refine ⟨threshold_valid hs hm (fun k => Nat.le_refl (tau k)), ?_⟩
  unfold residue tau
  omega


/-- Canonical-row control: the complement enumeration of
`c = (0,2,…,14)` really produces the concrete `α, β` above. -/
theorem ctrlC_valid : Valid ctrlC := by
  unfold Valid ctrlC
  decide

theorem ctrl_compSeq_beta :
    betaOf (compSeq ctrlC ctrlC_valid) = ctrlβ ∧
    alphaOf (compSeq ctrlC ctrlC_valid) = ctrlα := by
  constructor
  · apply funext
    decide
  · apply funext
    decide

/-- Falsifier control: if `s` meets `c`, the canonical row need not be
valid — disjointness of the complement cannot be dropped. -/
theorem ctrl_canonical_invalid :
    ¬ ValidRow (.pair ctrlC (betaOf fun i => i.val)
        (alphaOf fun i => i.val)) := by
  intro h
  obtain ⟨_, _, _, hαc, _⟩ := h
  exact hαc 0 0 rfl

/-- Boundary control: `α(c) < β(c)` componentwise, strictly, for every
valid `c` (the two interleaved halves of the complement). -/
theorem ctrl_alpha_lt_beta {c : Edge} (hc : Valid c) (k : Fin 8) :
    alphaOf (compSeq c hc) k < betaOf (compSeq c hc) k :=
  alphaOf_lt_betaOf (compSeq_strict c hc) k

/-! ## Concrete enumeration: `allEdges` / `eEdges` completeness

`combos k lo` generates, in lexicographic order, the increasing
`k`-lists with entries in `[lo, 25)`.  `allEdges` is `combos 8 0`
read as edges; `eEdges` is its non-threshold sublist — the concrete
variable list `E` of the C++ checker.  Membership in both is proved
to be exactly validity (resp. validity + non-thresholdness), with
duplicate-freeness, so the completeness hypotheses of
`family_bound_of_complete` are discharged outright
(`family_bound_concrete`): no enumeration hypothesis remains.
Support of a canonical pair row in `eEdges` likewise reduces to the
two non-thresholdness facts alone (`pair_row_support_eEdges`). -/

/-- Increasing `k`-lists with entries in `[lo, 25)`, lexicographic. -/
def combos : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, lo =>
      (List.range' lo (25 - lo)).flatMap fun x =>
        (combos k (x + 1)).map (x :: ·)

/-- The lists `combos k lo` generates, as a predicate. -/
def IncBound (k lo : Nat) (l : List Nat) : Prop :=
  l.length = k ∧ List.Pairwise (· < ·) l ∧ ∀ x ∈ l, lo ≤ x ∧ x < 25

theorem mem_range'_bound {x lo : Nat} (h : x ∈ List.range' lo (25 - lo)) :
    lo ≤ x ∧ x < 25 := by
  rw [List.mem_range'] at h
  obtain ⟨i, hi, rfl⟩ := h
  omega

theorem mem_range'_of_bound {x lo : Nat} (h1 : lo ≤ x) (h2 : x < 25) :
    x ∈ List.range' lo (25 - lo) := by
  rw [List.mem_range']
  exact ⟨x - lo, by omega, by omega⟩

theorem mem_combos {k lo : Nat} {l : List Nat} :
    l ∈ combos k lo ↔ IncBound k lo l := by
  induction k generalizing lo l with
  | zero =>
      constructor
      · intro h
        simp only [combos, List.mem_singleton] at h
        subst h
        exact ⟨rfl, List.Pairwise.nil, by simp⟩
      · intro h
        have hl : l = [] := List.length_eq_zero_iff.mp h.1
        simp [combos, hl]
  | succ k ih =>
      constructor
      · intro h
        simp only [combos, List.mem_flatMap, List.mem_map] at h
        obtain ⟨x, hx, m, hm, rfl⟩ := h
        obtain ⟨hlo, hx25⟩ := mem_range'_bound hx
        obtain ⟨hlen, hpair, hbnd⟩ := ih.mp hm
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun y hy => Nat.lt_of_succ_le (hbnd y hy).1, hpair⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hlo, hx25⟩
          · obtain ⟨h1, h2⟩ := hbnd y hy
            omega
      · intro h
        obtain ⟨hlen, hpair, hbnd⟩ := h
        cases l with
        | nil => simp at hlen
        | cons x m =>
            rw [List.pairwise_cons] at hpair
            have hx := hbnd x (by simp)
            have hm : m ∈ combos k (x + 1) := by
              apply ih.mpr
              refine ⟨by simpa using hlen, hpair.2, fun y hy => ?_⟩
              obtain ⟨-, hy25⟩ := hbnd y (List.mem_cons_of_mem x hy)
              exact ⟨hpair.1 y hy, hy25⟩
            simp only [combos, List.mem_flatMap, List.mem_map]
            exact ⟨x, mem_range'_of_bound hx.1 hx.2, m, hm, rfl⟩

theorem nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hf a (by simp),
        ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
          (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c
            (List.mem_cons_of_mem a hc)),
        fun x hx y hy hxy => ?_⟩
      subst hxy
      simp only [List.mem_flatMap] at hy
      obtain ⟨b, hb, hyb⟩ := hy
      exact hdisj a (by simp) b (List.mem_cons_of_mem a hb)
        (fun hab => hl.1 (hab ▸ hb)) x hx hyb

theorem combos_nodup (k lo : Nat) : (combos k lo).Nodup := by
  induction k generalizing lo with
  | zero => simp [combos]
  | succ k ih =>
      simp only [combos]
      apply nodup_flatMap
      · exact List.nodup_range' 1 (by omega)
      · intro x _
        apply nodup_map_inj (ih (x + 1))
        intro a _ b _ hab
        exact List.cons.inj hab |>.2
      · intro x _ y _ hxy l hl hly
        simp only [List.mem_map] at hl hly
        obtain ⟨m, -, rfl⟩ := hl
        obtain ⟨m', -, hm'⟩ := hly
        exact hxy (List.cons.inj hm').1.symm

/-- An 8-list read as an edge. -/
def edgeOf (l : List Nat) (h : l.length = 8) : Edge :=
  fun k => l.get ⟨k.val, by rw [h]; exact k.isLt⟩

/-- An edge read as its increasing 8-list. -/
def listOfEdge (e : Edge) : List Nat := (List.finRange 8).map e

theorem edgeOf_listOfEdge (e : Edge) (h : (listOfEdge e).length = 8) :
    edgeOf (listOfEdge e) h = e := by
  funext k
  simp [edgeOf, listOfEdge]

theorem listOfEdge_edgeOf (l : List Nat) (h : l.length = 8) :
    listOfEdge (edgeOf l h) = l := by
  unfold listOfEdge edgeOf
  apply List.ext_getElem
  · simp [h]
  · intro i _ _
    simp

theorem edgeOf_valid {l : List Nat} (h : l.length = 8)
    (hb : IncBound 8 0 l) : Valid (edgeOf l h) := by
  obtain ⟨-, hpair, hbnd⟩ := hb
  constructor
  · intro k
    exact (hbnd _ (List.get_mem _ _)).2
  · intro k m hkm
    have := (List.pairwise_iff_getElem.mp hpair) k.val m.val
      (by rw [h]; exact k.isLt) (by rw [h]; exact m.isLt) hkm
    simpa [edgeOf] using this

theorem incBound_listOfEdge {e : Edge} (he : Valid e) :
    IncBound 8 0 (listOfEdge e) := by
  refine ⟨by simp [listOfEdge], ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [listOfEdge, List.length_map, List.length_finRange] at hi hj
    have h1 : (listOfEdge e)[i]'(by simp [listOfEdge]; omega) = e ⟨i, hi⟩ := by
      simp [listOfEdge]
    have h2 : (listOfEdge e)[j]'(by simp [listOfEdge]; omega) = e ⟨j, hj⟩ := by
      simp [listOfEdge]
    rw [h1, h2]
    exact he.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · intro x hx
    simp only [listOfEdge, List.mem_map, List.mem_finRange] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨Nat.zero_le _, he.1 k⟩

/-- The concrete list of all valid edges: `combos 8 0` as edges. -/
def allEdges : List Edge :=
  (combos 8 0).filterMap fun l =>
    if h : l.length = 8 then some (edgeOf l h) else none

theorem mem_allEdges_iff {e : Edge} : e ∈ allEdges ↔ Valid e := by
  constructor
  · intro h
    simp only [allEdges, List.mem_filterMap] at h
    obtain ⟨l, hl, hsome⟩ := h
    by_cases hlen : l.length = 8
    · simp only [hlen, dite_true] at hsome
      have he : e = edgeOf l hlen := Option.some.inj hsome.symm
      rw [he]
      exact edgeOf_valid hlen (mem_combos.mp hl)
    · simp only [hlen, dite_false] at hsome
      cases hsome
  · intro he
    simp only [allEdges, List.mem_filterMap]
    refine ⟨listOfEdge e, mem_combos.mpr (incBound_listOfEdge he), ?_⟩
    have hlen : (listOfEdge e).length = 8 := by simp [listOfEdge]
    simp only [hlen, dite_true, edgeOf_listOfEdge]

theorem nodup_filterMap_inj {α β : Type} {f : α → Option β} {l : List α}
    (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ y, f a = some y → f b = some y → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      have ih' := ih hl.2 (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      cases hfa : f a with
      | none =>
          simp only [List.filterMap_cons_none hfa]
          exact ih'
      | some y =>
          simp only [List.filterMap_cons_some hfa, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hmem
          simp only [List.mem_filterMap] at hmem
          obtain ⟨b, hb, hfb⟩ := hmem
          have hab : a = b :=
            hinj a (by simp) b (List.mem_cons_of_mem a hb) y hfa hfb
          exact hl.1 (hab ▸ hb)

theorem allEdges_nodup : allEdges.Nodup := by
  apply nodup_filterMap_inj (combos_nodup 8 0)
  intro a ha b hb y hya hyb
  by_cases hla : a.length = 8
  · by_cases hlb : b.length = 8
    · simp only [hla, dite_true] at hya
      simp only [hlb, dite_true] at hyb
      have h1 : edgeOf a hla = y := Option.some.inj hya
      have h2 : edgeOf b hlb = y := Option.some.inj hyb
      have : listOfEdge (edgeOf a hla) = listOfEdge (edgeOf b hlb) := by
        rw [h1, h2]
      rwa [listOfEdge_edgeOf, listOfEdge_edgeOf] at this
    · simp only [hlb, dite_false] at hyb
      cases hyb
  · simp only [hla, dite_false] at hya
    cases hya

/-- Decidable non-threshold test: some coordinate below `τ`. -/
def nonThrB (e : Edge) : Bool :=
  (List.finRange 8).any fun k => decide (e k < tau k)

theorem nonThrB_iff {e : Edge} : nonThrB e = true ↔ NonThreshold e := by
  unfold nonThrB NonThreshold
  simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq,
    true_and]
  constructor
  · rintro ⟨k, hk⟩ hthr
    exact absurd (hthr k) (by omega)
  · intro h
    apply Classical.byContradiction
    intro hcon
    apply h
    intro k
    by_cases hk : tau k ≤ e k
    · exact hk
    · exact absurd ⟨k, by omega⟩ hcon

/-- The concrete variable list `E`: valid non-threshold edges. -/
def eEdges : List Edge := allEdges.filter nonThrB

theorem mem_eEdges_iff {e : Edge} :
    e ∈ eEdges ↔ Valid e ∧ NonThreshold e := by
  simp only [eEdges, List.mem_filter, mem_allEdges_iff]
  constructor
  · rintro ⟨hv, hb⟩
    exact ⟨hv, nonThrB_iff.mp hb⟩
  · rintro ⟨hv, hnt⟩
    exact ⟨hv, nonThrB_iff.mpr hnt⟩

theorem eEdges_nodup : eEdges.Nodup :=
  nodup_filter _ allEdges_nodup

theorem eEdges_sub_allEdges : ∀ e ∈ eEdges, e ∈ allEdges :=
  fun _e he => (List.mem_filter.mp he).1

/-- Canonical pair-row support in the concrete `E` is exactly the two
non-thresholdness facts; validity of `β(c)` is already unconditional. -/
theorem pair_row_support_eEdges {c : Edge} (hc : Valid c)
    (hcNT : NonThreshold c)
    (hβNT : NonThreshold (betaOf (compSeq c hc))) :
    ValidRow (.pair c (betaOf (compSeq c hc)) (alphaOf (compSeq c hc)))
      ∧ SupportIn (.pair c (betaOf (compSeq c hc))
          (alphaOf (compSeq c hc))) eEdges :=
  pair_row_of_comp_support hc
    (mem_eEdges_iff.mpr ⟨hc, hcNT⟩)
    (mem_eEdges_iff.mpr ⟨beta_comp_valid hc, hβNT⟩)

/-- Final assembly with concrete enumeration: shifted `F`, rows valid
and supported in the concrete `eEdges`, and the verified bound give
`|F| = Σ_{e ∈ allEdges} x_e ≤ 591261`.  No completeness, enumeration,
or support-list hypothesis remains — only shiftedness (compression),
row validity/support facts, and kernel evaluation of the bound. -/
theorem family_bound_concrete {F : Edge → Prop} (hs : Shifted F)
    (hm : NoThree F) (hFvalid : ∀ e, F e → Valid e)
    (rows : List (Row × Nat))
    (hrows : ∀ r ∈ rows, ValidRow r.1 ∧ SupportIn r.1 eEdges)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs rows + (eEdges.map fun e => max 0 (D - Acoef rows e)).sum
      < D * 591262) :
    (allEdges.map (ind F)).sum ≤ 591261 :=
  family_bound_of_complete hs hm hFvalid eEdges_nodup allEdges_nodup
    (fun _e he => mem_allEdges_iff.mpr he) eEdges_sub_allEdges
    (fun _e hv hnt => mem_eEdges_iff.mpr ⟨hv, hnt⟩) rows hrows hD hbound

/-- Enumeration controls: `τ` is in `allEdges` but not in `eEdges`
(threshold boundary); the control edge `ctrlC` is in `eEdges`;
a non-increasing tuple is in neither (falsifier). -/
theorem ctrl_tau_mem_all_not_e : tau ∈ allEdges ∧ tau ∉ eEdges := by
  have htau : Valid tau := by
    constructor
    · intro k; unfold tau; have := k.isLt; omega
    · intro k m h; unfold tau; omega
  refine ⟨mem_allEdges_iff.mpr htau, fun h => ?_⟩
  exact (mem_eEdges_iff.mp h).2 (fun k => Nat.le_refl (tau k))

theorem ctrl_ctrlC_mem_eEdges : ctrlC ∈ eEdges := by
  apply mem_eEdges_iff.mpr
  refine ⟨ctrlC_valid, fun hthr => ?_⟩
  have h0 := hthr 0
  unfold tau ctrlC at h0
  simp at h0

theorem ctrl_invalid_not_mem :
    (fun _ => 0 : Edge) ∉ allEdges ∧ (fun _ => 0 : Edge) ∉ eEdges := by
  have hnv : ¬ Valid (fun _ => 0 : Edge) := by
    intro h
    have := h.2 0 1 (by decide)
    simp at this
  exact ⟨fun h => hnv (mem_allEdges_iff.mp h),
    fun h => hnv (mem_eEdges_iff.mp h).1⟩


/-! ## Mechanism bridge: shift-diamond telescoping, pair-star aggregation

Promotion test (exact): a mechanism imported from the Sidon /
trifference lanes — many conflicts sharing one point (star), signed
cancellation around a cycle (diamond) — is promoted here only if it
preserves the certificate's exact data `Acoef`/`Rhs` for every edge,
hence `B` exactly, while compressing stored rows.  Both mechanisms
below pass that test in Lean.  They are also, provably, already in
the cone of the existing (S)/(P) rows (telescoping is an equality of
coefficient vectors; the star is a sum of pair rows), so the same
test falsifies them as LP-bound-strengthening: their value is exact
kernel-row compression/evaluation (the `diamond.cpp` flow rerouting
that cut shift rows `4,106,178 → 1,197,723` with `B` unchanged), not
a new bound.  No novelty is claimed for the bound itself. -/

theorem acoef_cons (r : Row × Nat) (rows : List (Row × Nat)) (e : Edge) :
    Acoef (r :: rows) e = (r.2 : Int) * coeff r.1 e + Acoef rows e := by
  simp [Acoef]

theorem acoef_append (rows₁ rows₂ : List (Row × Nat)) (e : Edge) :
    Acoef (rows₁ ++ rows₂) e = Acoef rows₁ e + Acoef rows₂ e := by
  simp [Acoef, List.map_append, List.sum_append]

theorem rhs_append (rows₁ rows₂ : List (Row × Nat)) :
    Rhs (rows₁ ++ rows₂) = Rhs rows₁ + Rhs rows₂ := by
  simp [Rhs, List.map_append, List.sum_append]

/-- A chain of unit shift rows `a → b → …` (the shift-flow path). -/
def shiftPath : Edge → List Edge → List (Row × Nat)
  | _, [] => []
  | a, b :: rest => (Row.shift b a, 1) :: shiftPath b rest

theorem getLast?_getD_cons (x : Edge) (xs : List Edge) (a b : Edge) :
    (x :: xs).getLast?.getD a = (x :: xs).getLast?.getD b := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih (x := y)

/-- Telescoping: a shift path's coefficient vector is the endpoint
difference, independent of the intermediate vertices. -/
theorem acoef_shiftPath (a : Edge) (l : List Edge) (e : Edge) :
    Acoef (shiftPath a l) e
      = pt (l.getLast?.getD a) e - pt a e := by
  induction l generalizing a with
  | nil => simp [shiftPath, Acoef]
  | cons b rest ih =>
      rw [shiftPath, acoef_cons, ih]
      cases rest with
      | nil => simp [coeff]
      | cons c rest' =>
          have hlast : (c :: rest').getLast?.getD b
              = (b :: c :: rest').getLast?.getD a :=
            getLast?_getD_cons c rest' b a
          rw [hlast]
          simp only [coeff]
          omega

theorem rhs_cons (r : Row × Nat) (rows : List (Row × Nat)) :
    Rhs (r :: rows) = (r.2 : Int) * rhs r.1 + Rhs rows := by
  simp [Rhs]

theorem rhs_shiftPath (a : Edge) (l : List Edge) :
    Rhs (shiftPath a l) = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
      rw [shiftPath, rhs_cons, ih]
      simp [rhs]

/-- Diamond rerouting: the two paths `a→b→d` and `a→c→d` around a
coordinate diamond have identical `Acoef` (every edge) and `Rhs`, so
rerouting unit shift flow around the diamond preserves `B` exactly.
This is the Lean soundness of `diamond.cpp` cycle cancellation. -/
theorem diamond_acoef (a b c d e : Edge) :
    Acoef (shiftPath a [b, d]) e = Acoef (shiftPath a [c, d]) e := by
  rw [acoef_shiftPath, acoef_shiftPath]
  simp

theorem diamond_rhs (a b c d : Edge) :
    Rhs (shiftPath a [b, d]) = Rhs (shiftPath a [c, d]) := by
  rw [rhs_shiftPath, rhs_shiftPath]

/-- Replacing a diamond path inside a full row list preserves the
certificate bound expression `Rhs + Σ max(0, D - A_e)` exactly, for
every `E` and `D` — compressed certificates certify the same `B`. -/
theorem diamond_bound_invariant (pre post : List (Row × Nat))
    (a b c d : Edge) (E : List Edge) (D : Int) :
    Rhs (pre ++ shiftPath a [b, d] ++ post)
        + (E.map fun e =>
            max 0 (D - Acoef (pre ++ shiftPath a [b, d] ++ post) e)).sum
      = Rhs (pre ++ shiftPath a [c, d] ++ post)
        + (E.map fun e =>
            max 0 (D - Acoef (pre ++ shiftPath a [c, d] ++ post) e)).sum := by
  have hA : ∀ e, Acoef (pre ++ shiftPath a [b, d] ++ post) e
      = Acoef (pre ++ shiftPath a [c, d] ++ post) e := by
    intro e
    rw [acoef_append, acoef_append, acoef_append, acoef_append,
      diamond_acoef a b c d e]
  have hR : Rhs (pre ++ shiftPath a [b, d] ++ post)
      = Rhs (pre ++ shiftPath a [c, d] ++ post) := by
    rw [rhs_append, rhs_append, rhs_append, rhs_append, diamond_rhs a b c d]
  rw [hR, sum_congr (fun e _ => by rw [hA e])]

/-- Validity of shift-path rows along a componentwise chain of valid
edges (so rerouted rows stay checker-valid when the diamond's four
corners are valid and ordered). -/
theorem shiftPath_valid {a : Edge} {l : List Edge}
    (ha : Valid a) (hl : ∀ b ∈ l, Valid b)
    (hchain : ∀ u ∈ a :: l, ∀ v ∈ l, ∀ k, u k ≤ v k) :
    ∀ r ∈ shiftPath a l, ValidRow r.1 := by
  induction l generalizing a with
  | nil => simp [shiftPath]
  | cons b rest ih =>
      intro r hr
      simp only [shiftPath, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨ha, hchain a (by simp) b (by simp)⟩
      · exact ih (hl b (by simp))
          (fun x hx => hl x (List.mem_cons_of_mem b hx))
          (fun u hu v hv k => hchain u
            (by rcases List.mem_cons.mp hu with rfl | hu
                · exact List.mem_cons_of_mem a (by simp)
                · exact List.mem_cons_of_mem a
                    (List.mem_cons_of_mem b hu))
            v (List.mem_cons_of_mem b hv) k) r hr

/-- Pair-star aggregation (Sidon-star shape): arbitrarily many pair
conflicts may share the single edge `β`; summing their pair rows
gives `Σ_{c ∈ cs} x_c + |cs| · x_β ≤ |cs|`.  Exact, and already in
the (P)-cone — an evaluation/compression identity, not a stronger
LP row (promotion test above). -/
theorem pair_star {F : Edge → Prop} (hs : Shifted F) (hm : NoThree F)
    {β : Edge} {cs : List Edge}
    (h : ∀ c ∈ cs, ∃ α, Valid α ∧ (∀ k, α k ≤ β k)
      ∧ Apart α β ∧ Apart α c ∧ Apart β c) :
    (cs.map (ind F)).sum + (cs.length : Int) * ind F β
      ≤ (cs.length : Int) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      obtain ⟨α, hα, hle, hαβ, hαc, hβc⟩ := h c (by simp)
      have hpair : ind F c + ind F β ≤ 1 :=
        pair_valid hs hm hα hle hαβ hαc hβc
      have ih' : (cs.map (ind F)).sum + (cs.length : Int) * ind F β
          ≤ (cs.length : Int) :=
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      simp only [List.map_cons, List.sum_cons]
      have hlen : (((c :: cs).length : Nat) : Int)
          = (cs.length : Int) + 1 := by
        simp [List.length_cons, Int.natCast_add]
      rw [hlen, Int.add_mul, Int.one_mul]
      omega

/-- Diamond control: rerouting through the other corner of a concrete
coordinate diamond preserves coefficients; a broken chain (wrong
endpoint) does not (falsifier). -/
theorem ctrl_diamond :
    Acoef (shiftPath ctrlC [ctrlβ, ctrlβ]) ctrlβ
      = Acoef (shiftPath ctrlC [ctrlα, ctrlβ]) ctrlβ
    ∧ Acoef (shiftPath ctrlC [ctrlβ]) ctrlβ
      ≠ Acoef (shiftPath ctrlC [ctrlα]) ctrlβ := by
  constructor
  · exact diamond_acoef _ _ _ _ _
  · rw [acoef_shiftPath, acoef_shiftPath]
    simp [pt_self, pt_of_ne (show ctrlβ ≠ ctrlα from by
      intro hcon
      have := congrFun hcon 0
      simp [ctrlβ, ctrlα] at this),
      pt_of_ne (show ctrlβ ≠ ctrlC from by
      intro hcon
      have := congrFun hcon 0
      simp [ctrlβ, ctrlC] at this)]



/-! ## General-r shifted maximizer: adjacent compression (classical shifting)

Spec (Lamport): for every `r n`, every family `F` of valid `r`-edges in
`[n]` with no three pairwise disjoint members, and every duplicate-free
list `E` containing exactly the valid edges, there is a left-shifted
(componentwise down-set) family `G`, still with no three pairwise
disjoint members, with the same `E`-size as `F`
(`gshifted_maximizer`).  No case split on `r` occurs anywhere: the only
move is adjacent compression `S_{i,i+1}`, which preserves size and the
no-3-matching property and strictly drops the coordinate-sum potential
whenever it moves anything; iterating it (induction on the potential)
reaches a shifted family.  Instantiated at `(r,n) = (8,25)` with
`E = allEdges` this discharges the shifted-maximizer hypothesis of
`family_bound_concrete` (`family_bound_concrete_unshifted`).

This is the classical shifting/compression argument (Erdős–Ko–Rado
shifting; cf. Bence–Muk arXiv:2612.17085 §2 for the matching use),
formalized here for general `r`; no novelty is claimed for the
mathematics, and the `r = 7` priority remains Bence–Muk's. -/

/-- An `r`-edge, as its increasing enumeration. -/
abbrev GEdge (r : Nat) := Fin r → Nat

/-- Valid `r`-edge in `[n]`: entries `< n`, strictly increasing. -/
def GValid (r n : Nat) (a : GEdge r) : Prop :=
  (∀ k, a k < n) ∧ (∀ k l, k.val < l.val → a k < a l)

/-- Left-shifted (down-set) at general `(r, n)`. -/
def GShifted {r : Nat} (n : Nat) (F : GEdge r → Prop) : Prop :=
  ∀ {a b : GEdge r}, F a → GValid r n b → (∀ k, b k ≤ a k) → F b

/-- Pairwise disjoint `r`-edges. -/
def GApart {r : Nat} (a b : GEdge r) : Prop :=
  ∀ k l, a k ≠ b l

/-- No three pairwise disjoint members, general `r`. -/
def GNoThree {r : Nat} (F : GEdge r → Prop) : Prop :=
  ∀ {a b c : GEdge r}, F a → F b → F c →
    GApart a b → GApart a c → GApart b c → False

/-- Indicator of `F`, as an exact integer. -/
noncomputable def gind {r : Nat} (F : GEdge r → Prop) (e : GEdge r) : Int :=
  @ite Int (F e) (Classical.propDecidable _) 1 0

theorem gind_eq_one {r : Nat} {F : GEdge r → Prop} {e : GEdge r}
    (h : F e) : gind F e = 1 := by
  unfold gind
  split
  · rfl
  · contradiction

theorem gind_eq_zero {r : Nat} {F : GEdge r → Prop} {e : GEdge r}
    (h : ¬ F e) : gind F e = 0 := by
  unfold gind
  split
  · contradiction
  · rfl

theorem gind_cases {r : Nat} (F : GEdge r → Prop) (e : GEdge r) :
    gind F e = 0 ∨ gind F e = 1 := by
  by_cases h : F e
  · exact Or.inr (gind_eq_one h)
  · exact Or.inl (gind_eq_zero h)

/-- `v` occurs among the coordinates of `a`. -/
def GHas {r : Nat} (a : GEdge r) (v : Nat) : Prop :=
  ∃ k, a k = v

theorem gapart_iff {r : Nat} {a b : GEdge r} :
    GApart a b ↔ ∀ v, ¬ (GHas a v ∧ GHas b v) := by
  constructor
  · rintro h v ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    exact h k l (by rw [hk, hl])
  · intro h k l hkl
    exact h (a k) ⟨⟨k, rfl⟩, ⟨l, by rw [← hkl]⟩⟩

/-- Adjacent swap `τ_i`: replace `i` by `i+1` if `i` occurs and `i+1`
does not; replace `i+1` by `i` if `i+1` occurs and `i` does not;
identity otherwise.  Pointwise, so no choice of coordinate is needed. -/
noncomputable def gswap {r : Nat} (i : Nat) (a : GEdge r) : GEdge r :=
  fun k =>
    @ite Nat (a k = i ∧ ¬ GHas a (i + 1)) (Classical.propDecidable _) (i + 1)
      (@ite Nat (a k = i + 1 ∧ ¬ GHas a i) (Classical.propDecidable _) i (a k))

theorem gswap_apply_lower {r : Nat} {i : Nat} {a : GEdge r}
    (hhi : ¬ GHas a (i + 1)) (k : Fin r) :
    gswap i a k = if a k = i then i + 1 else a k := by
  unfold gswap
  by_cases hk : a k = i
  · simp [hk, hhi]
  · have h2 : ¬ (a k = i + 1 ∧ ¬ GHas a i) := by
      rintro ⟨h1, -⟩
      exact hhi ⟨k, h1⟩
    simp [hk, h2]

theorem gswap_apply_upper {r : Nat} {i : Nat} {a : GEdge r}
    (hlo : ¬ GHas a i) (k : Fin r) :
    gswap i a k = if a k = i + 1 then i else a k := by
  unfold gswap
  by_cases hk : a k = i + 1
  · have h1 : ¬ (a k = i ∧ ¬ GHas a (i + 1)) := by
      rintro ⟨h, -⟩
      omega
    simp [hk, hlo]
  · have h1 : ¬ (a k = i ∧ ¬ GHas a (i + 1)) := by
      rintro ⟨h, -⟩
      exact hlo ⟨k, h⟩
    simp [hk, h1]

theorem gswap_apply_fixed {r : Nat} {i : Nat} {a : GEdge r}
    (h : (GHas a i ∧ GHas a (i + 1)) ∨ (¬ GHas a i ∧ ¬ GHas a (i + 1)))
    (k : Fin r) : gswap i a k = a k := by
  unfold gswap
  rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have h1 : ¬ (a k = i ∧ ¬ GHas a (i + 1)) := fun hc => hc.2 hhi
    have h2 : ¬ (a k = i + 1 ∧ ¬ GHas a i) := fun hc => hc.2 hlo
    simp [h1, h2]
  · have h1 : ¬ (a k = i ∧ ¬ GHas a (i + 1)) := by
      rintro ⟨hc, -⟩
      exact hlo ⟨k, hc⟩
    have h2 : ¬ (a k = i + 1 ∧ ¬ GHas a i) := by
      rintro ⟨hc, -⟩
      exact hhi ⟨k, hc⟩
    simp [h1, h2]

theorem gswap_eq_self_fixed {r : Nat} {i : Nat} {a : GEdge r}
    (h : (GHas a i ∧ GHas a (i + 1)) ∨ (¬ GHas a i ∧ ¬ GHas a (i + 1))) :
    gswap i a = a :=
  funext (gswap_apply_fixed h)

/-- `τ_i` is an involution on all edges, valid or not. -/
theorem gswap_gswap {r : Nat} (i : Nat) (a : GEdge r) :
    gswap i (gswap i a) = a := by
  by_cases hlo : GHas a i <;> by_cases hhi : GHas a (i + 1)
  · rw [gswap_eq_self_fixed (Or.inl ⟨hlo, hhi⟩),
      gswap_eq_self_fixed (Or.inl ⟨hlo, hhi⟩)]
  · -- lower: τa has i+1, not i; τ swaps back
    apply funext
    intro k
    have hτhi : GHas (gswap i a) (i + 1) := by
      obtain ⟨k₀, hk₀⟩ := hlo
      exact ⟨k₀, by rw [gswap_apply_lower hhi, ite_eq_left hk₀]⟩
    have hτlo : ¬ GHas (gswap i a) i := by
      rintro ⟨k₀, hk₀⟩
      rw [gswap_apply_lower hhi] at hk₀
      by_cases h : a k₀ = i
      · rw [ite_eq_left h] at hk₀; omega
      · rw [ite_eq_right h] at hk₀; exact h hk₀
    rw [gswap_apply_upper hτlo]
    by_cases hk : a k = i
    · have : gswap i a k = i + 1 := by
        rw [gswap_apply_lower hhi, ite_eq_left hk]
      rw [ite_eq_left this, hk]
    · have h1 : gswap i a k = a k := by
        rw [gswap_apply_lower hhi, ite_eq_right hk]
      have h2 : gswap i a k ≠ i + 1 := by
        rw [h1]
        intro hc
        exact hhi ⟨k, hc⟩
      rw [ite_eq_right h2, h1]
  · -- upper: symmetric
    apply funext
    intro k
    have hτlo : GHas (gswap i a) i := by
      obtain ⟨k₀, hk₀⟩ := hhi
      exact ⟨k₀, by rw [gswap_apply_upper hlo, ite_eq_left hk₀]⟩
    have hτhi : ¬ GHas (gswap i a) (i + 1) := by
      rintro ⟨k₀, hk₀⟩
      rw [gswap_apply_upper hlo] at hk₀
      by_cases h : a k₀ = i + 1
      · rw [ite_eq_left h] at hk₀; omega
      · rw [ite_eq_right h] at hk₀; exact h hk₀
    rw [gswap_apply_lower hτhi]
    by_cases hk : a k = i + 1
    · have : gswap i a k = i := by
        rw [gswap_apply_upper hlo, ite_eq_left hk]
      rw [ite_eq_left this, hk]
    · have h1 : gswap i a k = a k := by
        rw [gswap_apply_upper hlo, ite_eq_right hk]
      have h2 : gswap i a k ≠ i := by
        rw [h1]
        intro hc
        exact hlo ⟨k, hc⟩
      rw [ite_eq_right h2, h1]
  · rw [gswap_eq_self_fixed (Or.inr ⟨hlo, hhi⟩),
      gswap_eq_self_fixed (Or.inr ⟨hlo, hhi⟩)]

/-- Membership after an adjacent swap, away from `{i, i+1}` unchanged;
at `i, i+1` it flips exactly in the one-sided cases. -/
theorem ghas_gswap {r : Nat} {i v : Nat} {a : GEdge r}
    (hv : v ≠ i) (hv1 : v ≠ i + 1) :
    GHas (gswap i a) v ↔ GHas a v := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hhi : GHas a (i + 1)
    · by_cases hlo : GHas a i
      · rw [gswap_apply_fixed (Or.inl ⟨hlo, hhi⟩)] at hk
        exact ⟨k, hk⟩
      · rw [gswap_apply_upper hlo] at hk
        by_cases h : a k = i + 1
        · rw [ite_eq_left h] at hk; exact absurd hk.symm hv
        · rw [ite_eq_right h] at hk; exact ⟨k, hk⟩
    · rw [gswap_apply_lower hhi] at hk
      by_cases h : a k = i
      · rw [ite_eq_left h] at hk; exact absurd hk.symm hv1
      · rw [ite_eq_right h] at hk; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    by_cases hhi : GHas a (i + 1)
    · by_cases hlo : GHas a i
      · rw [gswap_apply_fixed (Or.inl ⟨hlo, hhi⟩), hk]
      · rw [gswap_apply_upper hlo]
        have h : a k ≠ i + 1 := by rw [hk]; exact hv1
        rw [ite_eq_right h, hk]
    · rw [gswap_apply_lower hhi]
      have h : a k ≠ i := by rw [hk]; exact hv
      rw [ite_eq_right h, hk]

theorem ghas_gswap_lower {r : Nat} {i : Nat} {a : GEdge r}
    (hlo : GHas a i) (hhi : ¬ GHas a (i + 1)) :
    GHas (gswap i a) (i + 1) ∧ ¬ GHas (gswap i a) i := by
  constructor
  · obtain ⟨k₀, hk₀⟩ := hlo
    exact ⟨k₀, by rw [gswap_apply_lower hhi, ite_eq_left hk₀]⟩
  · rintro ⟨k₀, hk₀⟩
    rw [gswap_apply_lower hhi] at hk₀
    by_cases h : a k₀ = i
    · rw [ite_eq_left h] at hk₀; omega
    · rw [ite_eq_right h] at hk₀; exact h hk₀

theorem ghas_gswap_upper {r : Nat} {i : Nat} {a : GEdge r}
    (hhi : GHas a (i + 1)) (hlo : ¬ GHas a i) :
    GHas (gswap i a) i ∧ ¬ GHas (gswap i a) (i + 1) := by
  constructor
  · obtain ⟨k₀, hk₀⟩ := hhi
    exact ⟨k₀, by rw [gswap_apply_upper hlo, ite_eq_left hk₀]⟩
  · rintro ⟨k₀, hk₀⟩
    rw [gswap_apply_upper hlo] at hk₀
    by_cases h : a k₀ = i + 1
    · rw [ite_eq_left h] at hk₀; omega
    · rw [ite_eq_right h] at hk₀; exact h hk₀

/-- Strictly increasing enumerations are injective. -/
theorem gvalid_inj {r n : Nat} {a : GEdge r} (ha : GValid r n a)
    {k l : Fin r} (h : a k = a l) : k = l := by
  apply Fin.ext
  by_cases hkl : k.val < l.val
  · have := ha.2 k l hkl; omega
  · by_cases hlk : l.val < k.val
    · have := ha.2 l k hlk; omega
    · omega

/-- `τ_i` preserves validity when `i + 1 < n`.  Adjacency is what makes
this true on enumerations: the swapped coordinate cannot collide with
a neighbour. -/
theorem gvalid_gswap {r n i : Nat} (hi : i + 1 < n) {a : GEdge r}
    (ha : GValid r n a) : GValid r n (gswap i a) := by
  constructor
  · intro k
    by_cases hhi : GHas a (i + 1)
    · by_cases hlo : GHas a i
      · rw [gswap_apply_fixed (Or.inl ⟨hlo, hhi⟩)]; exact ha.1 k
      · rw [gswap_apply_upper hlo]
        by_cases h : a k = i + 1
        · rw [ite_eq_left h] <;> omega
        · rw [ite_eq_right h]; exact ha.1 k
    · rw [gswap_apply_lower hhi]
      by_cases h : a k = i
      · rw [ite_eq_left h]; exact hi
      · rw [ite_eq_right h]; exact ha.1 k
  · intro k l hkl
    have hakl : a k < a l := ha.2 k l hkl
    by_cases hhi : GHas a (i + 1)
    · by_cases hlo : GHas a i
      · rw [gswap_apply_fixed (Or.inl ⟨hlo, hhi⟩),
          gswap_apply_fixed (Or.inl ⟨hlo, hhi⟩)]
        exact hakl
      · rw [gswap_apply_upper hlo, gswap_apply_upper hlo]
        by_cases hk : a k = i + 1 <;> by_cases hl : a l = i + 1
        · rw [ite_eq_left hk, ite_eq_left hl] <;> omega
        · rw [ite_eq_left hk, ite_eq_right hl] <;> omega
        · rw [ite_eq_right hk, ite_eq_left hl]
          have hne : a k ≠ i := fun hc => hlo ⟨k, hc⟩
          omega
        · rw [ite_eq_right hk, ite_eq_right hl]; exact hakl
    · rw [gswap_apply_lower hhi, gswap_apply_lower hhi]
      by_cases hk : a k = i <;> by_cases hl : a l = i
      · rw [ite_eq_left hk, ite_eq_left hl] <;> omega
      · rw [ite_eq_left hk, ite_eq_right hl]
        have hne : a l ≠ i + 1 := fun hc => hhi ⟨l, hc⟩
        omega
      · rw [ite_eq_right hk, ite_eq_left hl] <;> omega
      · rw [ite_eq_right hk, ite_eq_right hl]; exact hakl


/-- Adjacent compression `S_{i,i+1} F`: on each pair
`{b, τ_i b}` with `b` lower (`i ∈ b`, `i+1 ∉ b`), move an upper-only
member down; otherwise agree with `F`. -/
noncomputable def gcompress {r : Nat} (i : Nat) (F : GEdge r → Prop)
    (b : GEdge r) : Prop :=
  @ite Prop (GHas b i ∧ ¬ GHas b (i + 1)) (Classical.propDecidable _)
    (F b ∨ F (gswap i b))
    (@ite Prop (GHas b (i + 1) ∧ ¬ GHas b i) (Classical.propDecidable _)
      (F b ∧ F (gswap i b)) (F b))

theorem gcompress_lower {r i : Nat} {F : GEdge r → Prop} {b : GEdge r}
    (hlo : GHas b i) (hhi : ¬ GHas b (i + 1)) :
    gcompress i F b ↔ F b ∨ F (gswap i b) := by
  unfold gcompress
  simp [hlo, hhi]

theorem gcompress_upper {r i : Nat} {F : GEdge r → Prop} {b : GEdge r}
    (hhi : GHas b (i + 1)) (hlo : ¬ GHas b i) :
    gcompress i F b ↔ F b ∧ F (gswap i b) := by
  unfold gcompress
  simp [hlo, hhi]

theorem gcompress_fixed {r i : Nat} {F : GEdge r → Prop} {b : GEdge r}
    (h : (GHas b i ∧ GHas b (i + 1)) ∨ (¬ GHas b i ∧ ¬ GHas b (i + 1))) :
    gcompress i F b ↔ F b := by
  unfold gcompress
  rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> simp [hlo, hhi]

/-- A compressed member was already in `F`, or is a lower edge whose
upper partner was in `F` (a moved member). -/
theorem gcompress_mem_cases {r i : Nat} {F : GEdge r → Prop} {b : GEdge r}
    (hb : gcompress i F b) :
    F b ∨ (GHas b i ∧ ¬ GHas b (i + 1) ∧ F (gswap i b)) := by
  by_cases hlo : GHas b i <;> by_cases hhi : GHas b (i + 1)
  · exact Or.inl ((gcompress_fixed (Or.inl ⟨hlo, hhi⟩)).mp hb)
  · rcases (gcompress_lower hlo hhi).mp hb with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hlo, hhi, h⟩
  · exact Or.inl ((gcompress_upper hhi hlo).mp hb).1
  · exact Or.inl ((gcompress_fixed (Or.inr ⟨hlo, hhi⟩)).mp hb)

theorem gcompress_valid {r n i : Nat} (hi : i + 1 < n)
    {F : GEdge r → Prop} (hF : ∀ e, F e → GValid r n e)
    {b : GEdge r} (hb : gcompress i F b) : GValid r n b := by
  rcases gcompress_mem_cases hb with h | ⟨-, -, h⟩
  · exact hF b h
  · have hv := gvalid_gswap hi (hF _ h)
    rwa [gswap_gswap] at hv

theorem gnot_has_of_apart {r : Nat} {a b : GEdge r} {v : Nat}
    (hab : GApart a b) (ha : GHas a v) : ¬ GHas b v :=
  fun hb => gapart_iff.mp hab v ⟨ha, hb⟩

/-- Swapping `a` keeps it apart from any `b` avoiding both `i, i+1`. -/
theorem gapart_gswap_of_not_has {r i : Nat} {a b : GEdge r}
    (hab : GApart a b) (hbi : ¬ GHas b i) (hbi1 : ¬ GHas b (i + 1)) :
    GApart (gswap i a) b := by
  rw [gapart_iff] at hab ⊢
  intro v ⟨ha, hb⟩
  by_cases hv : v = i
  · exact hbi (hv ▸ hb)
  · by_cases hv1 : v = i + 1
    · exact hbi1 (hv1 ▸ hb)
    · exact hab v ⟨(ghas_gswap hv hv1).mp ha, hb⟩

/-- Swapping a lower edge and an upper edge apart from each other
keeps them apart: the only possible new common values are `i`
(absent from the swapped lower) and `i+1` (absent from the swapped
upper). -/
theorem gapart_gswap_gswap {r i : Nat} {x y : GEdge r}
    (hxy : GApart x y)
    (hxi : GHas x i) (hxi1 : ¬ GHas x (i + 1))
    (hyi1 : GHas y (i + 1)) (hyi : ¬ GHas y i) :
    GApart (gswap i x) (gswap i y) := by
  rw [gapart_iff] at hxy ⊢
  intro v ⟨hx, hy⟩
  by_cases hv : v = i
  · exact (ghas_gswap_lower hxi hxi1).2 (hv ▸ hx)
  · by_cases hv1 : v = i + 1
    · exact (ghas_gswap_upper hyi1 hyi).2 (hv1 ▸ hy)
    · exact hxy v ⟨(ghas_gswap hv hv1).mp hx, (ghas_gswap hv hv1).mp hy⟩

/-- One moved member cannot create a 3-matching: the other two members
are unmoved (they avoid `i`), at most one contains `i+1`, and in each
case an explicit triple in `F` results.  This is the classical
compression argument, with no split on `r`. -/
theorem gcompress_noThree_aux {r i : Nat} {F : GEdge r → Prop}
    (hm : GNoThree F) {x y z : GEdge r}
    (hx : gcompress i F x) (hy : gcompress i F y) (hz : gcompress i F z)
    (hxy : GApart x y) (hxz : GApart x z) (hyz : GApart y z)
    (hxF : ¬ F x) : False := by
  have hxm : GHas x i ∧ ¬ GHas x (i + 1) ∧ F (gswap i x) := by
    rcases gcompress_mem_cases hx with h | h
    · exact absurd h hxF
    · exact h
  obtain ⟨hxi, hxi1, hxτ⟩ := hxm
  have hyi : ¬ GHas y i := gnot_has_of_apart hxy hxi
  have hzi : ¬ GHas z i := gnot_has_of_apart hxz hxi
  have hyF : F y := by
    by_cases h : F y
    · exact h
    · rcases gcompress_mem_cases hy with h' | ⟨h'yi, -, -⟩
      · exact absurd h' h
      · exact absurd h'yi hyi
  have hzF : F z := by
    by_cases h : F z
    · exact h
    · rcases gcompress_mem_cases hz with h' | ⟨h'zi, -, -⟩
      · exact absurd h' h
      · exact absurd h'zi hzi
  by_cases hy1 : GHas y (i + 1) <;> by_cases hz1 : GHas z (i + 1)
  · exact gnot_has_of_apart hyz hy1 hz1
  · -- y contains i+1, z does not: triple τx, τy, z in F
    obtain ⟨-, hyτ⟩ := (gcompress_upper hy1 hyi).mp hy
    exact hm hxτ hyτ hzF
      (gapart_gswap_gswap hxy hxi hxi1 hy1 hyi)
      (gapart_gswap_of_not_has hxz hzi hz1)
      (gapart_gswap_of_not_has hyz hzi hz1)
  · -- z contains i+1, y does not: triple τx, y, τz in F
    obtain ⟨-, hzτ⟩ := (gcompress_upper hz1 hzi).mp hz
    have hyz' : GApart y z := hyz
    exact hm hxτ hyF hzτ
      (gapart_gswap_of_not_has hxy hyi hy1)
      (gapart_gswap_gswap hxz hxi hxi1 hz1 hzi)
      (by
        -- y apart τz: symmetric form of gapart_gswap_of_not_has
        rw [gapart_iff] at hyz' ⊢
        intro v ⟨hvy, hvz⟩
        by_cases hv : v = i
        · exact hyi (hv ▸ hvy)
        · by_cases hv1 : v = i + 1
          · exact (ghas_gswap_upper hz1 hzi).2 (hv1 ▸ hvz)
          · exact hyz' v ⟨hvy, (ghas_gswap hv hv1).mp hvz⟩)
  · -- neither contains i+1: triple τx, y, z in F
    exact hm hxτ hyF hzF
      (gapart_gswap_of_not_has hxy hyi hy1)
      (gapart_gswap_of_not_has hxz hzi hz1)
      hyz

/-- Adjacent compression preserves the no-3-matching property. -/
theorem gcompress_noThree {r i : Nat} {F : GEdge r → Prop}
    (hm : GNoThree F) : GNoThree (gcompress i F) := by
  intro a b c ha hb hc hab hac hbc
  by_cases haF : F a
  · by_cases hbF : F b
    · by_cases hcF : F c
      · exact hm haF hbF hcF hab hac hbc
      · exact gcompress_noThree_aux hm hc ha hb
          (fun k l h => hac l k h.symm) (fun k l h => hbc l k h.symm) hab hcF
    · exact gcompress_noThree_aux hm hb ha hc
        (fun k l h => hab l k h.symm) hbc hac hbF
  · exact gcompress_noThree_aux hm ha hb hc hab hac hbc haF



/-! ### List-sum helpers (exact integers, core Lean) -/

theorem gsum_congr {α : Type} {E : List α} {f g : α → Int}
    (h : ∀ e ∈ E, f e = g e) : (E.map f).sum = (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun e he => h e (List.mem_cons_of_mem a he))]

theorem gsum_le_sum {α : Type} {E : List α} {f g : α → Int}
    (h : ∀ e ∈ E, f e ≤ g e) : (E.map f).sum ≤ (E.map g).sum := by
  induction E with
  | nil => exact Int.le_refl 0
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun e he => h e (List.mem_cons_of_mem a he))
    omega

theorem gsum_nonneg {α : Type} {E : List α} {f : α → Int}
    (h0 : ∀ e ∈ E, 0 ≤ f e) : 0 ≤ (E.map f).sum := by
  induction E with
  | nil => exact Int.le_refl 0
  | cons b E ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h0 b (by simp)
    have h2 := ih (fun e he => h0 e (List.mem_cons_of_mem b he))
    omega

theorem gsum_pos_of_mem {α : Type} {E : List α} {f : α → Int} {a : α}
    (h0 : ∀ e ∈ E, 0 ≤ f e) (ha : a ∈ E) (hpos : 0 < f a) :
    0 < (E.map f).sum := by
  induction E with
  | nil => cases ha
  | cons b E ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with hba | haE
    · subst hba
      have h2 : 0 ≤ (E.map f).sum :=
        gsum_nonneg (fun e he => h0 e (List.mem_cons_of_mem a he))
      omega
    · have h1 := h0 b (by simp)
      have h2 := ih (fun e he => h0 e (List.mem_cons_of_mem b he)) haE
      omega

/-- Sum over a duplicate-free list closed under an involution is
invariant under that involution. -/
theorem gsum_map_involution_aux {α : Type}
    {τ : α → α} (hτ : ∀ a, τ (τ a) = a) :
    ∀ (n : Nat) (E : List α), E.length ≤ n → E.Nodup →
      (∀ e ∈ E, τ e ∈ E) → ∀ f : α → Int,
      (E.map fun e => f (τ e)).sum = (E.map f).sum := by
  intro n
  induction n with
  | zero =>
    intro E hlen _ _ f
    cases E with
    | nil => rfl
    | cons a E => simp at hlen
  | succ n ih =>
    intro E hlen hE hclosed f
    cases E with
    | nil => rfl
    | cons a E =>
      have haE : a ∉ E := (List.nodup_cons.mp hE).1
      have hE' : E.Nodup := (List.nodup_cons.mp hE).2
      have hlenE : E.length ≤ n := by
        simp only [List.length_cons] at hlen; omega
      by_cases hτa : τ a = a
      · have hclosed' : ∀ e ∈ E, τ e ∈ E := by
          intro e he
          rcases List.mem_cons.mp (hclosed e (List.mem_cons_of_mem a he))
            with h | h
          · have hea : e = a := by
              have h2 := congrArg τ h
              rw [hτ, hτa] at h2
              exact h2
            exact absurd (hea ▸ he) haE
          · exact h
        simp only [List.map_cons, List.sum_cons]
        rw [ih E hlenE hE' hclosed' f, hτa]
      · have hτaE : τ a ∈ E := by
          rcases List.mem_cons.mp (hclosed a (by simp)) with h | h
          · exact absurd h hτa
          · exact h
        obtain ⟨s, t, hst⟩ := List.append_of_mem hτaE
        subst hst
        -- E = s ++ τ a :: t; recurse on s ++ t
        have hnodup_st : (s ++ t).Nodup := by
          have h1 := (List.nodup_append.mp hE').1
          have h2 := (List.nodup_append.mp hE').2.1
          have hdisj := (List.nodup_append.mp hE').2.2
          rw [List.nodup_append]
          refine ⟨h1, (List.nodup_cons.mp h2).2, fun x hx y hy hxy => ?_⟩
          exact hdisj x hx y (List.mem_cons_of_mem _ hy) hxy
        have hτa_not : τ a ∉ s ++ t := by
          intro hmem
          rcases List.mem_append.mp hmem with h | h
          · exact (List.nodup_append.mp hE').2.2 (τ a) h (τ a) (by simp) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hE').2.1).1 h
        have hmem_st : ∀ x, x ∈ s ++ τ a :: t → x ≠ τ a → x ∈ s ++ t := by
          intro x hx hxne
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · rcases List.mem_cons.mp h with h' | h'
            · exact absurd h' hxne
            · exact List.mem_append.mpr (Or.inr h')
        have hclosed_st : ∀ e ∈ s ++ t, τ e ∈ s ++ t := by
          intro e he
          have heE : e ∈ s ++ τ a :: t := by
            rcases List.mem_append.mp he with h | h
            · exact List.mem_append.mpr (Or.inl h)
            · exact List.mem_append.mpr
                (Or.inr (List.mem_cons_of_mem _ h))
          have hτe : τ e ∈ a :: s ++ τ a :: t :=
            hclosed e (List.mem_cons_of_mem a heE)
          rcases List.mem_cons.mp hτe with h | h
          · -- τ e = a, so e = τ a, excluded
            have hea : e = τ a := by
              have h2 := congrArg τ h
              rw [hτ] at h2
              exact h2
            exact absurd (hea ▸ he) hτa_not
          · apply hmem_st _ h
            intro hcontra
            -- τ e = τ a, so e = a, but a ∉ E
            have hea : e = a := by
              have h2 := congrArg τ hcontra
              rw [hτ, hτ] at h2
              exact h2
            exact haE (hea ▸ heE)
        have hlen_st : (s ++ t).length ≤ n := by
          rw [List.length_append]
          simp only [List.length_append, List.length_cons] at hlenE
          omega
        have hrec := ih (s ++ t) hlen_st hnodup_st hclosed_st f
        -- Expand both sides over a :: s ++ τ a :: t
        have hexp : ∀ g : α → Int,
            ((a :: (s ++ τ a :: t)).map g).sum
              = g a + ((s ++ t).map g).sum + g (τ a) := by
          intro g
          simp only [List.map_cons, List.sum_cons, List.map_append,
            List.sum_append]
          omega
        rw [hexp (fun e => f (τ e)), hexp f, hτ a]
        have hrec' : ((s ++ t).map fun e => f (τ e)).sum
            = ((s ++ t).map f).sum := hrec
        omega

theorem gsum_map_involution {α : Type}
    {τ : α → α} (hτ : ∀ a, τ (τ a) = a) {E : List α} (hE : E.Nodup)
    (hclosed : ∀ e ∈ E, τ e ∈ E) (f : α → Int) :
    (E.map fun e => f (τ e)).sum = (E.map f).sum :=
  gsum_map_involution_aux hτ E.length E (Nat.le_refl _) hE hclosed f

/-! ### Size preservation and potential drop under compression -/

/-- Pair identity for size, lower edge: on each `τ_i`-pair,
compression preserves the total indicator. -/
theorem gcompress_pair_ind_lower {r i : Nat} {F : GEdge r → Prop}
    {b : GEdge r} (hlo : GHas b i) (hhi : ¬ GHas b (i + 1)) :
    gind (gcompress i F) b + gind (gcompress i F) (gswap i b)
      = gind F b + gind F (gswap i b) := by
  obtain ⟨hτhi, hτlo⟩ := ghas_gswap_lower hlo hhi
  have hlow : gcompress i F b ↔ F b ∨ F (gswap i b) :=
    gcompress_lower hlo hhi
  have hup : gcompress i F (gswap i b) ↔ F (gswap i b) ∧ F b := by
    have h := gcompress_upper (F := F) hτhi hτlo
    rwa [gswap_gswap] at h
  by_cases h1 : F b <;> by_cases h2 : F (gswap i b)
  · rw [gind_eq_one (hlow.mpr (Or.inl h1)),
      gind_eq_one (hup.mpr ⟨h2, h1⟩), gind_eq_one h1, gind_eq_one h2] <;> omega
  · rw [gind_eq_one (hlow.mpr (Or.inl h1)),
      gind_eq_zero (fun h => h2 (hup.mp h).1),
      gind_eq_one h1, gind_eq_zero h2] <;> omega
  · rw [gind_eq_one (hlow.mpr (Or.inr h2)),
      gind_eq_zero (fun h => h1 (hup.mp h).2),
      gind_eq_zero h1, gind_eq_one h2] <;> omega
  · rw [gind_eq_zero (fun h => by
          rcases hlow.mp h with h' | h'
          · exact h1 h'
          · exact h2 h'),
      gind_eq_zero (fun h => h2 (hup.mp h).1),
      gind_eq_zero h1, gind_eq_zero h2] <;> omega

theorem gcompress_pair_ind {r i : Nat} {F : GEdge r → Prop} (b : GEdge r) :
    gind (gcompress i F) b + gind (gcompress i F) (gswap i b)
      = gind F b + gind F (gswap i b) := by
  by_cases hlo : GHas b i <;> by_cases hhi : GHas b (i + 1)
  · rw [gswap_eq_self_fixed (Or.inl ⟨hlo, hhi⟩)]
    have h1 : gcompress i F b ↔ F b :=
      gcompress_fixed (Or.inl ⟨hlo, hhi⟩)
    by_cases hF : F b
    · rw [gind_eq_one (h1.mpr hF), gind_eq_one hF]
    · rw [gind_eq_zero (fun h => hF (h1.mp h)), gind_eq_zero hF]
  · exact gcompress_pair_ind_lower hlo hhi
  · obtain ⟨hτlo, hτhi⟩ := ghas_gswap_upper hhi hlo
    have h := gcompress_pair_ind_lower (F := F) hτlo hτhi
    rw [gswap_gswap] at h
    omega
  · rw [gswap_eq_self_fixed (Or.inr ⟨hlo, hhi⟩)]
    have h1 : gcompress i F b ↔ F b :=
      gcompress_fixed (Or.inr ⟨hlo, hhi⟩)
    by_cases hF : F b
    · rw [gind_eq_one (h1.mpr hF), gind_eq_one hF]
    · rw [gind_eq_zero (fun h => hF (h1.mp h)), gind_eq_zero hF]



/-- Coordinate sum of an edge: the potential weight. -/
def gcoordSum {r : Nat} (a : GEdge r) : Nat :=
  ((List.finRange r).map a).sum

theorem gsum_map_add_int {α : Type} (E : List α) (f g : α → Int) :
    (E.map fun e => f e + g e).sum = (E.map f).sum + (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem gsum_map_add_nat {α : Type} (E : List α) (f g : α → Nat) :
    (E.map fun e => f e + g e).sum = (E.map f).sum + (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem gsum_congr_nat {α : Type} {E : List α} {f g : α → Nat}
    (h : ∀ e ∈ E, f e = g e) : (E.map f).sum = (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun e he => h e (List.mem_cons_of_mem a he))]

theorem gsum_map_zero_nat {α : Type} (L : List α) :
    (L.map fun _ => (0 : Nat)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]

/-- Counting a unique occurrence in a duplicate-free list. -/
theorem gcount_unique {α : Type} {P : α → Prop} [DecidablePred P]
    {L : List α} (hL : L.Nodup) {a₀ : α} (ha₀ : a₀ ∈ L) (hP : P a₀)
    (huniq : ∀ x ∈ L, P x → x = a₀) :
    (L.map fun x => if P x then 1 else 0).sum = 1 := by
  induction L with
  | nil => cases ha₀
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hbL : b ∉ L := (List.nodup_cons.mp hL).1
    have hL' : L.Nodup := (List.nodup_cons.mp hL).2
    rcases List.mem_cons.mp ha₀ with hba | ha₀L
    · subst hba
      rw [ite_eq_left hP]
      have htail : (L.map fun x => if P x then 1 else 0).sum = 0 := by
        have hzero : ∀ x ∈ L, (if P x then 1 else 0) = 0 := by
          intro x hx
          rw [ite_eq_right]
          intro hPx
          exact hbL (huniq x (List.mem_cons_of_mem a₀ hx) hPx ▸ hx)
        rw [gsum_congr_nat hzero]
        exact gsum_map_zero_nat L
      omega
    · have hPb : ¬ P b := by
        intro hPb
        have := huniq b (by simp) hPb
        exact hbL (this ▸ ha₀L)
      rw [ite_eq_right hPb]
      have := ih hL' ha₀L
        (fun x hx hPx => huniq x (List.mem_cons_of_mem b hx) hPx)
      omega

/-- Swapping a lower edge up raises its coordinate sum by exactly 1:
validity makes the occurrence of `i` unique. -/
theorem gcoordSum_gswap_lower {r n i : Nat} {a : GEdge r}
    (ha : GValid r n a) (hlo : GHas a i) (hhi : ¬ GHas a (i + 1)) :
    gcoordSum (gswap i a) = gcoordSum a + 1 := by
  unfold gcoordSum
  have hpoint : ∀ k ∈ List.finRange r,
      gswap i a k = a k + (if a k = i then 1 else 0) := by
    intro k _
    rw [gswap_apply_lower hhi]
    by_cases hk : a k = i <;> simp [hk]
  rw [gsum_congr_nat hpoint, gsum_map_add_nat]
  obtain ⟨k₀, hk₀⟩ := hlo
  have hcount : ((List.finRange r).map
      fun k => if a k = i then 1 else 0).sum = 1 := by
    apply gcount_unique (List.nodup_finRange r) (List.mem_finRange k₀) hk₀
    intro x _ hx
    exact gvalid_inj ha (by rw [hx, hk₀])
  omega

theorem gcoordSum_gswap_upper {r n i : Nat} {a : GEdge r}
    (ha : GValid r n a) (hhi : GHas a (i + 1)) (hlo : ¬ GHas a i) :
    gcoordSum a = gcoordSum (gswap i a) + 1 := by
  obtain ⟨hτlo, hτhi⟩ := ghas_gswap_upper hhi hlo
  have hvalidτ : GValid r n (gswap i a) := by
    -- i + 1 occurs in a, so i + 1 < n
    obtain ⟨k₀, hk₀⟩ := hhi
    exact gvalid_gswap (by rw [← hk₀]; exact ha.1 k₀) ha
  have h := gcoordSum_gswap_lower hvalidτ hτlo hτhi
  rw [gswap_gswap] at h
  omega

/-- `E`-size of a family. -/
noncomputable def gsize {r : Nat} (E : List (GEdge r)) (F : GEdge r → Prop) : Int :=
  (E.map (gind F)).sum

/-- Coordinate-sum potential of a family over `E`. -/
noncomputable def gpotential {r : Nat} (E : List (GEdge r)) (F : GEdge r → Prop) : Int :=
  (E.map fun e => gind F e * (gcoordSum e : Int)).sum

theorem gpotential_nonneg {r : Nat} (E : List (GEdge r))
    (F : GEdge r → Prop) : 0 ≤ gpotential E F := by
  unfold gpotential
  apply gsum_nonneg
  intro e _
  rcases gind_cases F e with h | h <;> rw [h] <;> omega

/-- Compression preserves `E`-size for `E` the complete valid-edge
list: pair identity summed over the involution. -/
theorem gcompress_size {r n i : Nat} (hi : i + 1 < n)
    {E : List (GEdge r)} (hE : E.Nodup)
    (hEmem : ∀ e, GValid r n e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r n e) {F : GEdge r → Prop} :
    gsize E (gcompress i F) = gsize E F := by
  have hclosed : ∀ e ∈ E, gswap i e ∈ E :=
    fun e he => hEmem _ (gvalid_gswap hi (hEvalid e he))
  have hpair : ∀ G : GEdge r → Prop,
      (E.map fun e => gind G e + gind G (gswap i e)).sum
        = 2 * gsize E G := by
    intro G
    rw [gsum_map_add_int,
      gsum_map_involution (gswap_gswap i) hE hclosed (gind G)]
    unfold gsize
    omega
  have h1 : (E.map fun e =>
        gind (gcompress i F) e + gind (gcompress i F) (gswap i e)).sum
      = (E.map fun e => gind F e + gind F (gswap i e)).sum :=
    gsum_congr (fun e _ => gcompress_pair_ind e)
  rw [hpair, hpair] at h1
  omega

/-- Pair potential difference at a lower edge is nonnegative: the
moved member (upper present, lower absent) drops potential by 1,
every other configuration is unchanged. -/
theorem gcompress_pair_potential_lower {r n i : Nat} {F : GEdge r → Prop}
    {b : GEdge r} (hb : GValid r n b)
    (hlo : GHas b i) (hhi : ¬ GHas b (i + 1)) :
    0 ≤ (gind F b * (gcoordSum b : Int)
          + gind F (gswap i b) * (gcoordSum (gswap i b) : Int))
        - (gind (gcompress i F) b * (gcoordSum b : Int)
          + gind (gcompress i F) (gswap i b)
            * (gcoordSum (gswap i b) : Int)) := by
  obtain ⟨hτhi, hτlo⟩ := ghas_gswap_lower hlo hhi
  have hlow : gcompress i F b ↔ F b ∨ F (gswap i b) :=
    gcompress_lower hlo hhi
  have hup : gcompress i F (gswap i b) ↔ F (gswap i b) ∧ F b := by
    have h := gcompress_upper (F := F) hτhi hτlo
    rwa [gswap_gswap] at h
  have hw : (gcoordSum (gswap i b) : Int) = (gcoordSum b : Int) + 1 := by
    rw [gcoordSum_gswap_lower hb hlo hhi]
    omega
  by_cases h1 : F b <;> by_cases h2 : F (gswap i b)
  · rw [gind_eq_one h1, gind_eq_one h2,
      gind_eq_one (hlow.mpr (Or.inl h1)),
      gind_eq_one (hup.mpr ⟨h2, h1⟩)]
    omega
  · rw [gind_eq_one h1, gind_eq_zero h2,
      gind_eq_one (hlow.mpr (Or.inl h1)),
      gind_eq_zero (fun h => h2 (hup.mp h).1)]
    omega
  · rw [gind_eq_zero h1, gind_eq_one h2,
      gind_eq_one (hlow.mpr (Or.inr h2)),
      gind_eq_zero (fun h => h1 (hup.mp h).2)]
    omega
  · rw [gind_eq_zero h1, gind_eq_zero h2,
      gind_eq_zero (fun h => by
        rcases hlow.mp h with h' | h'
        · exact h1 h'
        · exact h2 h'),
      gind_eq_zero (fun h => h2 (hup.mp h).1)]
    omega

theorem gcompress_pair_potential_nonneg {r n i : Nat}
    {F : GEdge r → Prop} {b : GEdge r} (hb : GValid r n b) :
    0 ≤ (gind F b * (gcoordSum b : Int)
          + gind F (gswap i b) * (gcoordSum (gswap i b) : Int))
        - (gind (gcompress i F) b * (gcoordSum b : Int)
          + gind (gcompress i F) (gswap i b)
            * (gcoordSum (gswap i b) : Int)) := by
  by_cases hlo : GHas b i <;> by_cases hhi : GHas b (i + 1)
  · rw [gswap_eq_self_fixed (Or.inl ⟨hlo, hhi⟩)]
    have h1 : gcompress i F b ↔ F b :=
      gcompress_fixed (Or.inl ⟨hlo, hhi⟩)
    by_cases hF : F b
    · rw [gind_eq_one hF, gind_eq_one (h1.mpr hF)]; omega
    · rw [gind_eq_zero hF, gind_eq_zero (fun h => hF (h1.mp h))]; omega
  · exact gcompress_pair_potential_lower hb hlo hhi
  · obtain ⟨hτlo, hτhi⟩ := ghas_gswap_upper hhi hlo
    have hvalidτ : GValid r n (gswap i b) := by
      obtain ⟨k₀, hk₀⟩ := hhi
      exact gvalid_gswap (by rw [← hk₀]; exact hb.1 k₀) hb
    have h := gcompress_pair_potential_lower (F := F) hvalidτ hτlo hτhi
    rw [gswap_gswap] at h
    omega
  · rw [gswap_eq_self_fixed (Or.inr ⟨hlo, hhi⟩)]
    have h1 : gcompress i F b ↔ F b :=
      gcompress_fixed (Or.inr ⟨hlo, hhi⟩)
    by_cases hF : F b
    · rw [gind_eq_one hF, gind_eq_one (h1.mpr hF)]; omega
    · rw [gind_eq_zero hF, gind_eq_zero (fun h => hF (h1.mp h))]; omega

theorem gsum_map_neg_int {α : Type} (E : List α) (f : α → Int) :
    (E.map fun e => - f e).sum = - (E.map f).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- A nontrivial compression (upper member `u` whose lower partner is
absent) strictly drops the potential. -/
theorem gcompress_potential_lt {r n i : Nat} (hi : i + 1 < n)
    {E : List (GEdge r)} (hE : E.Nodup)
    (hEmem : ∀ e, GValid r n e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r n e) {F : GEdge r → Prop}
    {u : GEdge r} (huF : F u) (huvalid : GValid r n u)
    (huhi : GHas u (i + 1)) (hulo : ¬ GHas u i)
    (hτ : ¬ F (gswap i u)) :
    gpotential E (gcompress i F) < gpotential E F := by
  have hclosed : ∀ e ∈ E, gswap i e ∈ E :=
    fun e he => hEmem _ (gvalid_gswap hi (hEvalid e he))
  have hDnonneg : ∀ e ∈ E, 0 ≤ (gind F e * (gcoordSum e : Int)
        + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
      - (gind (gcompress i F) e * (gcoordSum e : Int)
        + gind (gcompress i F) (gswap i e)
          * (gcoordSum (gswap i e) : Int)) :=
    fun e he => gcompress_pair_potential_nonneg (hEvalid e he)
  have hDpos : 0 < (gind F u * (gcoordSum u : Int)
        + gind F (gswap i u) * (gcoordSum (gswap i u) : Int))
      - (gind (gcompress i F) u * (gcoordSum u : Int)
        + gind (gcompress i F) (gswap i u)
          * (gcoordSum (gswap i u) : Int)) := by
    obtain ⟨hτlo, hτhi⟩ := ghas_gswap_upper huhi hulo
    have hup : gcompress i F u ↔ F u ∧ F (gswap i u) :=
      gcompress_upper huhi hulo
    have hlow : gcompress i F (gswap i u) ↔ F (gswap i u) ∨ F u := by
      have h := gcompress_lower (F := F) hτlo hτhi
      rwa [gswap_gswap] at h
    have hw : (gcoordSum u : Int) = (gcoordSum (gswap i u) : Int) + 1 := by
      have h := gcoordSum_gswap_upper huvalid huhi hulo
      omega
    show 0 < (gind F u * (gcoordSum u : Int)
        + gind F (gswap i u) * (gcoordSum (gswap i u) : Int))
      - (gind (gcompress i F) u * (gcoordSum u : Int)
        + gind (gcompress i F) (gswap i u)
          * (gcoordSum (gswap i u) : Int))
    rw [gind_eq_one huF, gind_eq_zero hτ,
      gind_eq_zero (fun h => hτ (hup.mp h).2),
      gind_eq_one (hlow.mpr (Or.inr huF))]
    omega
  have hsumD : 0 < (E.map fun e =>
        (gind F e * (gcoordSum e : Int)
          + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
        - (gind (gcompress i F) e * (gcoordSum e : Int)
          + gind (gcompress i F) (gswap i e)
            * (gcoordSum (gswap i e) : Int))).sum :=
    gsum_pos_of_mem hDnonneg (hEmem u huvalid) hDpos
  have hpair : ∀ G : GEdge r → Prop,
      (E.map fun e => gind G e * (gcoordSum e : Int)
        + gind G (gswap i e) * (gcoordSum (gswap i e) : Int)).sum
        = 2 * gpotential E G := by
    intro G
    rw [gsum_map_add_int,
      gsum_map_involution (gswap_gswap i) hE hclosed
        (fun e => gind G e * (gcoordSum e : Int))]
    unfold gpotential
    omega
  have hDeq : (E.map fun e =>
        (gind F e * (gcoordSum e : Int)
          + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
        - (gind (gcompress i F) e * (gcoordSum e : Int)
          + gind (gcompress i F) (gswap i e)
            * (gcoordSum (gswap i e) : Int))).sum
      = 2 * gpotential E F - 2 * gpotential E (gcompress i F) := by
    have hcong : (E.map fun e =>
        (gind F e * (gcoordSum e : Int)
          + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
        - (gind (gcompress i F) e * (gcoordSum e : Int)
          + gind (gcompress i F) (gswap i e)
            * (gcoordSum (gswap i e) : Int))).sum
        = (E.map fun e =>
            (gind F e * (gcoordSum e : Int)
              + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
            - (gind (gcompress i F) e * (gcoordSum e : Int)
              + gind (gcompress i F) (gswap i e)
                * (gcoordSum (gswap i e) : Int))).sum :=
      gsum_congr (fun e _ => rfl)
    rw [hcong]
    -- sum of differences = difference of sums, by induction-free
    -- rearrangement through gsum_map_add_int with negated terms
    have hneg : ∀ G : GEdge r → Prop,
        (E.map fun e => - (gind G e * (gcoordSum e : Int)
          + gind G (gswap i e) * (gcoordSum (gswap i e) : Int))).sum
          = - (E.map fun e => gind G e * (gcoordSum e : Int)
            + gind G (gswap i e) * (gcoordSum (gswap i e) : Int)).sum :=
      fun G => gsum_map_neg_int E _
    have hsplit := gsum_map_add_int E
      (fun e => gind F e * (gcoordSum e : Int)
        + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
      (fun e => - (gind (gcompress i F) e * (gcoordSum e : Int)
        + gind (gcompress i F) (gswap i e)
          * (gcoordSum (gswap i e) : Int)))
    have hcong2 : (E.map fun e =>
          (gind F e * (gcoordSum e : Int)
            + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
          - (gind (gcompress i F) e * (gcoordSum e : Int)
            + gind (gcompress i F) (gswap i e)
              * (gcoordSum (gswap i e) : Int))).sum
        = (E.map fun e =>
            (gind F e * (gcoordSum e : Int)
              + gind F (gswap i e) * (gcoordSum (gswap i e) : Int))
            + - (gind (gcompress i F) e * (gcoordSum e : Int)
              + gind (gcompress i F) (gswap i e)
                * (gcoordSum (gswap i e) : Int))).sum :=
      gsum_congr (fun e _ => by omega)
    rw [hcong2, hsplit, hneg, hpair F, hpair (gcompress i F)]
    omega
  omega



/-! ### Non-shifted families yield a nontrivial adjacent compression -/

theorem gexists_minimal {p : Nat → Prop} (h : ∃ m, p m) :
    ∃ m, p m ∧ ∀ m' < m, ¬ p m' := by
  have aux : ∀ N, (∃ m ≤ N, p m) → ∃ m, p m ∧ ∀ m' < m, ¬ p m' := by
    intro N
    induction N with
    | zero =>
      rintro ⟨m, hm, hp⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨0, hp, fun m' hm' => by omega⟩
    | succ N ih =>
      rintro ⟨m, hm, hp⟩
      by_cases hex : ∃ m' ≤ N, p m'
      · exact ih hex
      · have hmN : m = N + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hex ⟨m, by omega, hp⟩
        subst hmN
        exact ⟨N + 1, hp, fun m' hm' hp' => hex ⟨m', by omega, hp'⟩⟩
  obtain ⟨m, hm⟩ := h
  exact aux m ⟨m, Nat.le_refl m, hm⟩

theorem gsum_le_sum_nat {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem gsum_lt_of_le_of_lt {α : Type} {L : List α} (hL : L.Nodup)
    {f g : α → Nat} (hle : ∀ x ∈ L, f x ≤ g x)
    {a : α} (ha : a ∈ L) (hlt : f a < g a) :
    (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hbL : b ∉ L := (List.nodup_cons.mp hL).1
    have hL' : L.Nodup := (List.nodup_cons.mp hL).2
    rcases List.mem_cons.mp ha with hba | haL
    · subst hba
      have htail := gsum_le_sum_nat
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
      omega
    · have h1 := hle b (by simp)
      have h2 := ih hL' (fun x hx => hle x (List.mem_cons_of_mem b hx))
        haL
      omega

theorem gcoordSum_eq_of_le {r : Nat} {a b : GEdge r}
    (hle : ∀ k, b k ≤ a k) (hsum : gcoordSum a = gcoordSum b) :
    ∀ k, b k = a k := by
  intro k
  apply Classical.byContradiction
  intro hne
  have hlt : b k < a k := by
    have := hle k
    omega
  have hsumlt : gcoordSum b < gcoordSum a := by
    unfold gcoordSum
    exact gsum_lt_of_le_of_lt (List.nodup_finRange r)
      (fun x _ => hle x) (List.mem_finRange k) hlt
  omega

/-- Walking from `a ∈ F` down to `b ≤ a` by adjacent steps: either some
step is a nontrivial compression, or `b ∈ F`.  The step decreases the
first deficient coordinate; minimality is what keeps `i = a k - 1`
absent from `a`, so the step is exactly `τ_i a`. -/
theorem gexists_nontrivial_or_mem {r n : Nat} {F : GEdge r → Prop} :
    ∀ (d : Nat) (a b : GEdge r), F a → GValid r n a → GValid r n b →
      (∀ k, b k ≤ a k) → gcoordSum a = gcoordSum b + d →
      (∃ i u, i + 1 < n ∧ F u ∧ GValid r n u ∧ GHas u (i + 1)
        ∧ ¬ GHas u i ∧ ¬ F (gswap i u)) ∨ F b := by
  intro d
  induction d with
  | zero =>
    intro a b haF ha hb hle hsum
    have heq : ∀ k, b k = a k :=
      gcoordSum_eq_of_le hle (by omega)
    have hba : b = a := funext heq
    exact Or.inr (hba ▸ haF)
  | succ d ih =>
    intro a b haF ha hb hle hsum
    by_cases hdef : ∃ k, b k < a k
    · obtain ⟨m, ⟨hmr, hmdef⟩, hmin⟩ := gexists_minimal
        (p := fun m => ∃ h : m < r, b ⟨m, h⟩ < a ⟨m, h⟩)
        (by obtain ⟨k, hk⟩ := hdef; exact ⟨k.val, k.isLt, hk⟩)
      -- k = first deficient coordinate, i + 1 = a k
      obtain ⟨i, hi⟩ : ∃ i, a ⟨m, hmr⟩ = i + 1 :=
        ⟨a ⟨m, hmr⟩ - 1, by omega⟩
      have hnotHas : ¬ GHas a i := by
        rintro ⟨l, hl⟩
        by_cases hlk : l.val < m
        · have hbl : b l < b ⟨m, hmr⟩ := hb.2 l ⟨m, hmr⟩ hlk
          exact hmin l.val hlk ⟨l.isLt, by
            show b l < a l
            have h1 : b ⟨m, hmr⟩ ≤ i := by omega
            have h2 : b l < i := by omega
            omega⟩
        · by_cases hlm : l.val = m
          · have hlk2 : l = ⟨m, hmr⟩ := Fin.ext hlm
            rw [hlk2] at hl
            omega
          · have hal : a ⟨m, hmr⟩ < a l :=
              ha.2 ⟨m, hmr⟩ l (by dsimp only; omega)
            omega
      have hi_lt : i + 1 < n := by
        rw [← hi]
        exact ha.1 ⟨m, hmr⟩
      by_cases hcF : F (gswap i a)
      · -- step down to c = τ_i a and recurse
        apply ih (gswap i a) b hcF (gvalid_gswap hi_lt ha) hb
        · intro t
          rw [gswap_apply_upper hnotHas]
          by_cases ht : a t = i + 1
          · rw [ite_eq_left ht]
            have htk : t = ⟨m, hmr⟩ :=
              gvalid_inj ha (by rw [ht, hi])
            subst htk
            omega
          · rw [ite_eq_right ht]
            exact hle t
        · have hcoord := gcoordSum_gswap_upper ha
            ⟨⟨m, hmr⟩, by rw [hi]⟩ hnotHas
          omega
      · exact Or.inl ⟨i, a, hi_lt, haF, ha,
          ⟨⟨m, hmr⟩, by rw [hi]⟩, hnotHas, hcF⟩
    · have heq : ∀ k, b k = a k := by
        intro k
        have h1 := hle k
        have h2 : ¬ b k < a k := fun h => hdef ⟨k, h⟩
        omega
      exact Or.inr ((funext heq) ▸ haF)

theorem gexists_nontrivial_of_not_shifted {r n : Nat}
    {F : GEdge r → Prop} (hFvalid : ∀ e, F e → GValid r n e)
    (hns : ¬ GShifted n F) :
    ∃ i u, i + 1 < n ∧ F u ∧ GValid r n u ∧ GHas u (i + 1)
      ∧ ¬ GHas u i ∧ ¬ F (gswap i u) := by
  by_cases hex : ∃ a b, F a ∧ GValid r n a ∧ GValid r n b
      ∧ (∀ k, b k ≤ a k) ∧ ¬ F b
  · obtain ⟨a, b, haF, ha, hb, hle, hbF⟩ := hex
    have hsumle : gcoordSum b ≤ gcoordSum a := by
      unfold gcoordSum
      exact gsum_le_sum_nat (fun x _ => hle x)
    rcases gexists_nontrivial_or_mem (gcoordSum a - gcoordSum b) a b
        haF ha hb hle (by omega) with h | h
    · exact h
    · exact absurd h hbF
  · exfalso
    apply hns
    intro a b haF hb hle
    by_cases hFb : F b
    · exact hFb
    · exfalso
      exact hex ⟨a, b, haF, hFvalid a haF, hb, hle, hFb⟩


/-! ### The shifted maximizer, general `r` -/

theorem gshifted_maximizer_aux {r n : Nat} {E : List (GEdge r)}
    (hE : E.Nodup) (hEmem : ∀ e, GValid r n e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r n e) :
    ∀ (k : Nat) (F : GEdge r → Prop),
      (∀ e, F e → GValid r n e) → GNoThree F →
      gpotential E F ≤ (k : Int) →
      ∃ G, GShifted n G ∧ GNoThree G ∧ (∀ e, G e → GValid r n e)
        ∧ gsize E G = gsize E F := by
  intro k
  induction k with
  | zero =>
    intro F hFvalid hm hpot
    by_cases hs : GShifted n F
    · exact ⟨F, hs, hm, hFvalid, rfl⟩
    · obtain ⟨i, u, hi, huF, huvalid, huhi, hulo, hτ⟩ :=
        gexists_nontrivial_of_not_shifted hFvalid hs
      have hlt := gcompress_potential_lt hi hE hEmem hEvalid
        huF huvalid huhi hulo hτ
      have hnonneg := gpotential_nonneg E (gcompress i F)
      omega
  | succ k ih =>
    intro F hFvalid hm hpot
    by_cases hs : GShifted n F
    · exact ⟨F, hs, hm, hFvalid, rfl⟩
    · obtain ⟨i, u, hi, huF, huvalid, huhi, hulo, hτ⟩ :=
        gexists_nontrivial_of_not_shifted hFvalid hs
      have hlt := gcompress_potential_lt hi hE hEmem hEvalid
        huF huvalid huhi hulo hτ
      obtain ⟨G, hGshifted, hGthree, hGvalid, hGsize⟩ :=
        ih (gcompress i F)
          (fun e he => gcompress_valid hi hFvalid he)
          (gcompress_noThree hm)
          (by omega)
      exact ⟨G, hGshifted, hGthree, hGvalid, by
        rw [hGsize, gcompress_size hi hE hEmem hEvalid]⟩

/-- **Shifted maximizer, general `r`.**  Every no-3-matching family of
valid `r`-edges in `[n]` has a left-shifted no-3-matching family of the
same `E`-size, for `E` the complete valid-edge list.  Adjacent
compression only; no case split on `r`. -/
theorem gshifted_maximizer {r n : Nat} {E : List (GEdge r)}
    (hE : E.Nodup) (hEmem : ∀ e, GValid r n e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r n e)
    {F : GEdge r → Prop} (hFvalid : ∀ e, F e → GValid r n e)
    (hm : GNoThree F) :
    ∃ G, GShifted n G ∧ GNoThree G ∧ (∀ e, G e → GValid r n e)
      ∧ gsize E G = gsize E F := by
  apply gshifted_maximizer_aux hE hEmem hEvalid
    (gpotential E F).toNat F hFvalid hm
  have h := Int.toNat_of_nonneg (gpotential_nonneg E F)
  omega

/-- Mechanism form: a bound for shifted families is a bound for all
families, at every `(r, n)`.  This is the bridge lemma of slate lane 2:
the pattern-LP / certificate work only ever has to bound shifted
families. -/
theorem gbound_of_shifted_bound {r n : Nat} {E : List (GEdge r)}
    (hE : E.Nodup) (hEmem : ∀ e, GValid r n e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r n e)
    {F : GEdge r → Prop} (hFvalid : ∀ e, F e → GValid r n e)
    (hm : GNoThree F) {B : Int}
    (hB : ∀ G, GShifted n G → GNoThree G →
      (∀ e, G e → GValid r n e) → gsize E G ≤ B) :
    gsize E F ≤ B := by
  obtain ⟨G, hGs, hG3, hGv, hGsize⟩ :=
    gshifted_maximizer hE hEmem hEvalid hFvalid hm
  rw [← hGsize]
  exact hB G hGs hG3 hGv

/-- The Erdős matching family statement at `n = 3r + 1`, general `r`:
bounding shifted no-3-matching families by `B` bounds every
no-3-matching family by `B`.  (The value of `B` is the certificate /
pattern-LP input, per `r`; shifting itself is now uniform in `r`.) -/
theorem gmatching_bound_general_r {r : Nat} {E : List (GEdge r)}
    (hE : E.Nodup) (hEmem : ∀ e, GValid r (3 * r + 1) e → e ∈ E)
    (hEvalid : ∀ e ∈ E, GValid r (3 * r + 1) e)
    {F : GEdge r → Prop} (hFvalid : ∀ e, F e → GValid r (3 * r + 1) e)
    (hm : GNoThree F) {B : Int}
    (hB : ∀ G, GShifted (3 * r + 1) G → GNoThree G →
      (∀ e, G e → GValid r (3 * r + 1) e) → gsize E G ≤ B) :
    gsize E F ≤ B :=
  gbound_of_shifted_bound hE hEmem hEvalid hFvalid hm hB



/-! ### Bridge to `(r, n) = (8, 25)`: the shifted wall is discharged -/

theorem gvalid_8_25 {a : Edge} : GValid 8 25 a ↔ Valid a := Iff.rfl

theorem gshifted_25 {F : Edge → Prop} : GShifted 25 F ↔ Shifted F :=
  Iff.rfl

theorem gnoThree_8 {F : Edge → Prop} : GNoThree F ↔ NoThree F := Iff.rfl

/-- Shifted maximizer at `(8, 25)` over the concrete `allEdges`:
every no-3-matching family has a shifted no-3-matching family of the
same size.  This was the compression wall left by #174/#176/#181. -/
theorem shifted_maximizer_r8 {F : Edge → Prop}
    (hFvalid : ∀ e, F e → Valid e) (hm : NoThree F) :
    ∃ G, Shifted G ∧ NoThree G ∧ (∀ e, G e → Valid e)
      ∧ (allEdges.map (ind G)).sum = (allEdges.map (ind F)).sum := by
  obtain ⟨G, hGs, hG3, hGv, hGsize⟩ :=
    gshifted_maximizer allEdges_nodup
      (fun e he => mem_allEdges_iff.mpr he)
      (fun e he => mem_allEdges_iff.mp he) hFvalid hm
  exact ⟨G, hGs, hG3, hGv, hGsize⟩

/-- Final assembly with **no shifted hypothesis**: any no-3-matching
family of valid 8-edges, rows valid and supported in `eEdges`, and a
verified bound give `|F| ≤ 591261`.  Remaining inputs are exactly the
row-support facts and kernel evaluation of the bound; compression is
no longer among them. -/
theorem family_bound_concrete_unshifted {F : Edge → Prop}
    (hm : NoThree F) (hFvalid : ∀ e, F e → Valid e)
    (rows : List (Row × Nat))
    (hrows : ∀ r ∈ rows, ValidRow r.1 ∧ SupportIn r.1 eEdges)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs rows + (eEdges.map fun e => max 0 (D - Acoef rows e)).sum
      < D * 591262) :
    (allEdges.map (ind F)).sum ≤ 591261 := by
  obtain ⟨G, hGs, hG3, hGv, hGsize⟩ := shifted_maximizer_r8 hFvalid hm
  rw [← hGsize]
  exact family_bound_concrete hGs hG3 hGv rows hrows hD hbound

/-! ### Composition: stored certificate format → verifier (lane B)

The stored full certificate (`cert_full.bin.gz`, checked by
`check_full.cpp`) does not store pair-row witnesses: a pair row stores
only `c`, and the checker recomputes `β(c)`.  `StoredRow` is that
stored format (shift endpoints, pair `c` alone, matching triple, each
with a natural weight); `StoredRow.translate` expands it to the
witness-carrying `Row` interface above, computing `α(c), β(c)` from
the complement enumeration.  Composing with
`family_bound_concrete_unshifted` (general-`r` shifted maximizer +
concrete enumeration + certificate lemma) gives a single theorem from
stored rows to `|F| ≤ 591261` for an arbitrary, unshifted `F`.

Exact remaining hypotheses, nothing else: per stored row, the
`StoredOK` facts (shift: `lo` valid, `lo ≤ hi`, both endpoints
non-threshold i.e. in `eEdges`; pair: `c` and `β(c)` non-threshold —
validity of `α(c) ≤ β(c)` and all disjointness are discharged by
`canonical_pair_validRow_comp`; matching: pairwise apart, endpoints
in `eEdges`), and the numeric bound
`B(stored) < D * 591262` for the translated rows.  For the actual
certificate that is: `StoredOK` for the 1,915,570 stored rows
(1,197,723 shift / 670,303 pair / 47,544 matching) and kernel
evaluation of `B = 1210903022 < 2048 * 591262` over the 961,400
variables of `eEdges`.  Neither is claimed here; both remain
computational (exact int64 checker), so `f(25;8,3) ≤ 591261` is NOT
Lean end-to-end. -/

/-- A row of the stored certificate.  Pair rows store only `c`
(the validity proof `hc` is the checker's obligation, not data);
`α(c), β(c)` are recomputed by `translate`. -/
inductive StoredRow where
  | shift (hi lo : Edge) (w : Nat)
  | pair (c : Edge) (hc : Valid c) (w : Nat)
  | matching (a b c : Edge) (w : Nat)

/-- Expand a stored row to the witness-carrying verifier interface. -/
def StoredRow.translate : StoredRow → Row × Nat
  | .shift hi lo w => (.shift hi lo, w)
  | .pair c hc w =>
      (.pair c (betaOf (compSeq c hc)) (alphaOf (compSeq c hc)), w)
  | .matching a b c w => (.matching a b c, w)

/-- The per-row facts the stored-format checker must verify.  Pair-row
validity itself is not among them: it is a theorem
(`canonical_pair_validRow_comp`); only the two non-thresholdness
(support) facts remain. -/
def StoredOK : StoredRow → Prop
  | .shift hi lo _ =>
      Valid lo ∧ (∀ k, lo k ≤ hi k) ∧ hi ∈ eEdges ∧ lo ∈ eEdges
  | .pair c hc _ =>
      NonThreshold c ∧ NonThreshold (betaOf (compSeq c hc))
  | .matching a b c _ =>
      Apart a b ∧ Apart a c ∧ Apart b c
        ∧ a ∈ eEdges ∧ b ∈ eEdges ∧ c ∈ eEdges

/-- Every checker-accepted stored row translates to a valid,
`eEdges`-supported verifier row. -/
theorem storedRow_valid_support {s : StoredRow} (hs : StoredOK s) :
    ValidRow s.translate.1 ∧ SupportIn s.translate.1 eEdges := by
  cases s with
  | shift hi lo w =>
      obtain ⟨hlo, hle, hhiE, hloE⟩ := hs
      exact ⟨⟨hlo, hle⟩, hhiE, hloE⟩
  | pair c hc w =>
      obtain ⟨hcNT, hβNT⟩ := hs
      exact pair_row_support_eEdges hc hcNT hβNT
  | matching a b c w =>
      obtain ⟨hab, hac, hbc, haE, hbE, hcE⟩ := hs
      exact ⟨⟨hab, hac, hbc⟩, haE, hbE, hcE⟩

/-- **Composition theorem (shifted maximizer ∘ stored-format verifier).**
For an arbitrary family `F` of valid 8-edges in `[25]` with no three
pairwise disjoint members — no shifted hypothesis — a list of stored
certificate rows, each `StoredOK`, whose translated dual bound
satisfies `B < D * 591262` for some `D > 0`, forces
`|F| = Σ_{e ∈ allEdges} x_e ≤ 591261`.

Enumeration is discharged (concrete `allEdges`/`eEdges`), shifting is
discharged (general-`r` adjacent compression), pair witnesses are
discharged (canonical `α(c), β(c)`).  The only remaining inputs are
`StoredOK` for the actual stored rows and kernel evaluation of `B`;
see the section header for the exact quantification. -/
theorem family_bound_stored_unshifted {F : Edge → Prop}
    (hm : NoThree F) (hFvalid : ∀ e, F e → Valid e)
    (stored : List StoredRow)
    (hstored : ∀ s ∈ stored, StoredOK s)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs (stored.map StoredRow.translate)
      + (eEdges.map fun e =>
          max 0 (D - Acoef (stored.map StoredRow.translate) e)).sum
      < D * 591262) :
    (allEdges.map (ind F)).sum ≤ 591261 := by
  apply family_bound_concrete_unshifted hm hFvalid
    (stored.map StoredRow.translate) _ hD hbound
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact storedRow_valid_support (hstored s hs)

/-- The dual bound expression `B(rows, E, D)`, for controls. -/
noncomputable def boundExpr (rows : List (Row × Nat)) (E : List Edge)
    (D : Int) : Int :=
  Rhs rows + (E.map fun e => max 0 (D - Acoef rows e)).sum


/-! ## Sparse-fold soundness bridge to `boundExpr`

Generic core (index type `α`, decidable equality): a row is a sparse
term list with multiplicity (duplicate support points accumulate,
cancelling pairs cancel); `applyTerms` folds one weighted row by point
updates only at support points (`applyTerms_of_not_mem` is the sparsity
certificate); `sparseFun_eq_denseA` says the sparse fold equals the
dense coefficient sum at every point; `slackBound_congr` transports
pointwise equality to `rhs + Σ_{e ∈ E} max 0 (D - A e)`, the shape of
`boundExpr`.  Adapter below: `boundExpr_eq_sparseBoundExpr`.

Honest scope: fold *soundness*, not kernel feasibility.  Evaluating
the folded closure at each of 961,400 variables still traverses the
update chain; importing the 1,915,570 stored rows, proving `StoredOK`
for them, and a chunked/indexed kernel evaluation of
`B = 1210903022 < 2048 * 591262` remain the wall.  No novelty claim:
sparse accumulation is standard; the value is the exact bridge to the
`Acoef`/`boundExpr` interface. -/

variable {α : Type} [DecidableEq α]

/-- Point update: add `v` at support point `a`, nowhere else. -/
def addTerm (f : α → Int) (a : α) (v : Int) : α → Int :=
  fun e => if e = a then f e + v else f e

/-- Fold one weighted sparse row (term list, weight `w`) into `f`,
touching only the listed support points. -/
def applyTerms (f : α → Int) (w : Int) : List (α × Int) → α → Int
  | [] => f
  | (a, c) :: ts => applyTerms (addTerm f a (w * c)) w ts

/-- Dense coefficient contribution of one weighted term list at `e`. -/
def termSum (w : Int) (ts : List (α × Int)) (e : α) : Int :=
  (ts.map fun t => if e = t.1 then w * t.2 else 0).sum

theorem applyTerms_apply (ts : List (α × Int)) (f : α → Int)
    (w : Int) (e : α) :
    applyTerms f w ts e = f e + termSum w ts e := by
  induction ts generalizing f with
  | nil => simp [applyTerms, termSum]
  | cons t ts ih =>
      obtain ⟨a, c⟩ := t
      rw [applyTerms, ih]
      unfold addTerm termSum
      simp only [List.map_cons, List.sum_cons]
      by_cases h : e = a <;> simp [h] <;> omega

/-- Sparsity certificate: off-support points are untouched. -/
theorem applyTerms_of_not_mem {ts : List (α × Int)} {e : α}
    (h : e ∉ ts.map Prod.fst) (f : α → Int) (w : Int) :
    applyTerms f w ts e = f e := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨a, c⟩ := t
      have hea : e ≠ a := by
        intro he
        apply h
        simp [he]
      have hts : e ∉ ts.map Prod.fst := by
        intro hm
        apply h
        simp [hm]
      rw [applyTerms, ih hts]
      unfold addTerm
      simp [hea]

/-- Sparse coefficient function: fold all weighted rows into the
zero function, one point update per stored term.  Total updates
`= Σ rows, (terms row).length` (≤ 3 per row in the r=8 certificate:
3,878,684 touches at the stored census, vs 1,841,628,998,000 dense
coefficient operations). -/
def sparseFun (rows : List (List (α × Int) × Nat)) : α → Int :=
  rows.foldl (fun f r => applyTerms f (r.2 : Int) r.1) (fun _ => 0)

/-- Dense coefficient sum over all weighted rows at `e`
(the shape of the repo's `Acoef rows e`). -/
def denseA (rows : List (List (α × Int) × Nat)) (e : α) : Int :=
  (rows.map fun r => termSum (r.2 : Int) r.1 e).sum

theorem foldl_applyTerms_apply
    (rows : List (List (α × Int) × Nat)) (f : α → Int) (e : α) :
    rows.foldl (fun g r => applyTerms g (r.2 : Int) r.1) f e
      = f e + denseA rows e := by
  induction rows generalizing f with
  | nil => simp [denseA]
  | cons r rows ih =>
      simp only [List.foldl_cons]
      rw [ih, applyTerms_apply]
      unfold denseA
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **Fold soundness**: the sparse fold equals the dense
coefficient sum at every point. -/
theorem sparseFun_eq_denseA
    (rows : List (List (α × Int) × Nat)) (e : α) :
    sparseFun rows e = denseA rows e := by
  unfold sparseFun
  rw [foldl_applyTerms_apply]
  simp

/-- Points touched by no row keep coefficient zero. -/
theorem sparseFun_eq_zero_of_not_mem
    {rows : List (List (α × Int) × Nat)} {e : α}
    (h : ∀ r ∈ rows, e ∉ r.1.map Prod.fst) :
    sparseFun rows e = 0 := by
  unfold sparseFun
  induction rows with
  | nil => rfl
  | cons r rows ih =>
      simp only [List.foldl_cons]
      have hr : e ∉ r.1.map Prod.fst :=
        h r List.mem_cons_self
      have hrows : ∀ s ∈ rows, e ∉ s.1.map Prod.fst :=
        fun s hs => h s (List.mem_cons_of_mem r hs)
      -- fold starting from `applyTerms (fun _ => 0) ..`:
      -- reuse the general foldl identity and sparsity of the head row
      rw [foldl_applyTerms_apply, applyTerms_of_not_mem hr]
      have hdense : denseA rows e = 0 := by
        have := ih hrows
        unfold sparseFun at this
        rw [foldl_applyTerms_apply] at this
        simpa using this
      simp [hdense]

/-! ## Dual-bound transport (the `boundExpr` shape) -/

/-- `rhs + Σ_{e ∈ E} max 0 (D - A e)`. -/
def slackBound (rhs : Int) (A : α → Int) (E : List α) (D : Int) : Int :=
  rhs + (E.map fun e => max 0 (D - A e)).sum

theorem sum_congr_int {ι : Type} {E : List ι} {f g : ι → Int}
    (h : ∀ e ∈ E, f e = g e) : (E.map f).sum = (E.map g).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h e (by simp), ih (fun u hu => h u (List.mem_cons_of_mem e hu))]

omit [DecidableEq α] in
/-- Pointwise coefficient equality on `E` gives bound equality. -/
theorem slackBound_congr {rhs D : Int} {A B : α → Int} {E : List α}
    (h : ∀ e ∈ E, A e = B e) :
    slackBound rhs A E D = slackBound rhs B E D := by
  unfold slackBound
  rw [sum_congr_int (fun e he => by rw [h e he])]

/-- **Sparse bound = dense bound**, for any variable list `E`. -/
theorem slackBound_sparseFun_eq_denseA
    (rhs D : Int) (rows : List (List (α × Int) × Nat)) (E : List α) :
    slackBound rhs (sparseFun rows) E D
      = slackBound rhs (denseA rows) E D :=
  slackBound_congr (fun e _ => sparseFun_eq_denseA rows e)

/-! ## Adapter lemmas toward `Acoef`

Repo side: `Acoef rows e = Σ_r (r.2 : Int) * coeff r.1 e` and
`pt a e = if e = a then 1 else 0`.  If `coeff r e` is written as a
term sum `Σ_{t ∈ terms r} t.2 * pt t.1 e`, these two lemmas turn
`(w : Int) * coeff r e` into `termSum w (terms r) e`. -/

theorem sum_mul_left (w : Int) (l : List Int) :
    (l.map fun x => w * x).sum = w * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem mul_term_ite (w c : Int) {e a : α} :
    w * (c * (if e = a then (1 : Int) else 0))
      = if e = a then w * c else 0 := by
  by_cases h : e = a <;> simp [h]

/-! ## `DecidableEq` for the repo's edge type `Fin 8 → Nat`

Core Lean has no such instance; `Nat.decidableForallFin` supplies
decidability of the coordinatewise statement, and `funext` closes
the adapter.  This is what makes the sparse fold computable at the
repo's `Edge` type (the repo's `pt`/`coeff` are `noncomputable`
via `Classical.propDecidable`). -/

instance edgeDecidableEq : DecidableEq (Fin 8 → Nat) :=
  fun a b =>
    decidable_of_iff (∀ k, a k = b k)
      ⟨fun h => funext h, fun h k => by rw [h]⟩

/-! ## Controls: positive / falsifier / boundary -/

/-- Positive + duplicate-support accumulation: pair row with
`c = β` contributes coefficient 2 (multiplicity matters; a
set-based support representation would give 1 and fail here).
Rows: shift `x₀ - x₁` weight 2, pair `x₁ + x₁` weight 3. -/
theorem ctrl_positive_duplicate :
    sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)] 0 = 2
      ∧ sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)] 1 = 4
      ∧ sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)] 2 = 0 := by
  decide

/-- Falsifier: dropping one duplicate term changes the coefficient
(4 → 1 at point 1); the fold is not support-set semantics. -/
theorem ctrl_dropped_term_falsifier :
    sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1)], 3)] 1 = 1
      ∧ sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1)], 3)] 1
        ≠ sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)] 1 := by
  decide

/-- Boundary: shift row with `hi = lo` cancels exactly. -/
theorem ctrl_shift_cancel :
    sparseFun [([(5, 1), (5, -1)], 7)] 5 = 0 := by
  decide

/-- Boundary: empty row list, empty variable list. -/
theorem ctrl_empty :
    sparseFun ([] : List (List (Nat × Int) × Nat)) 3 = 0
      ∧ slackBound 42 (sparseFun ([] : List (List (Nat × Int) × Nat)))
          ([] : List Nat) 2048 = 42 := by
  decide

/-- Boundary: slack `max 0 (D - A)` at `A = D - 1, D, D + 1`. -/
theorem ctrl_slack_boundary (D : Int) :
    max 0 (D - (D - 1)) = 1
      ∧ max 0 (D - D) = 0
      ∧ max 0 (D - (D + 1)) = 0 := by
  constructor
  · rw [show D - (D - 1) = 1 by omega]
    decide
  constructor
  · rw [show D - D = 0 by omega]
    decide
  · rw [show D - (D + 1) = -1 by omega]
    decide

/-- Dense-vs-sparse agreement on the positive control, via the
theorem (not by computation): the bound at `D = 2048` over
`E = [0, 1, 2]` is the same computed either way. -/
theorem ctrl_bound_agreement :
    slackBound 3
        (sparseFun [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)])
        [0, 1, 2] 2048
      = slackBound 3
          (denseA [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)])
          [0, 1, 2] 2048 :=
  slackBound_sparseFun_eq_denseA 3 2048 _ [0, 1, 2]

/-! ## Adapter: sparse fold = `Acoef` / `boundExpr` (exact label)

Implication/core only: this proves the computable sparse-fold form
equals the dense `boundExpr` for every row list.  It does NOT prove
`StoredOK` for the 1,915,570 stored rows and does NOT kernel-evaluate
`B = 1210903022`; `f(25;8,3) = 591261` remains computational + written,
not Lean end-to-end, until those are discharged. -/

/-- Sparse term list of a row (support point, coefficient), with
multiplicity: pair row with `c = β` contributes coefficient 2. -/
def rowTerms : Row → List (Edge × Int)
  | .shift hi lo => [(hi, 1), (lo, -1)]
  | .pair c β _ => [(c, 1), (β, 1)]
  | .matching a b c => [(a, 1), (b, 1), (c, 1)]

theorem rowTerms_length_le (r : Row) : (rowTerms r).length ≤ 3 := by
  cases r <;> simp [rowTerms]

theorem pt_eq_ite (a e : Edge) :
    pt a e = if e = a then (1 : Int) else 0 := by
  by_cases h : e = a
  · subst h; simp [pt_self]
  · simp [h, pt_of_ne h]

theorem coeff_eq_termSum (r : Row) (e : Edge) :
    coeff r e = termSum 1 (rowTerms r) e := by
  cases r <;>
    simp only [coeff, rowTerms, termSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, pt_eq_ite] <;>
    (repeat split) <;> simp_all <;> (repeat split) <;> simp_all <;>
    omega

theorem termSum_smul (w : Int) (ts : List (Edge × Int)) (e : Edge) :
    termSum w ts e = w * termSum 1 ts e := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih =>
      obtain ⟨a, c⟩ := t
      simp only [termSum, List.map_cons, List.sum_cons] at ih ⊢
      split <;> simp [ih, Int.mul_add]

theorem acoef_eq_denseA (rows : List (Row × Nat)) (e : Edge) :
    Acoef rows e
      = denseA (rows.map fun r => (rowTerms r.1, r.2)) e := by
  unfold Acoef denseA
  simp only [List.map_map]
  apply sum_congr
  intro r _
  show (r.2 : Int) * coeff r.1 e = termSum (r.2 : Int) (rowTerms r.1) e
  rw [coeff_eq_termSum, termSum_smul (r.2 : Int)]

/-- Computable sparse form of the dual bound: fold each row's ≤3 terms
by point updates (`edgeDecidableEq` makes this computable at `Edge`,
where `pt`/`coeff`/`Acoef` are `noncomputable` via Classical). -/
def sparseBoundExpr (rows : List (Row × Nat)) (E : List Edge)
    (D : Int) : Int :=
  slackBound (Rhs rows)
    (sparseFun (rows.map fun r => (rowTerms r.1, r.2))) E D

/-- **Sparse bound = dense bound**, for every row list, variable list
and `D`.  Soundness bridge only; see exact-label note above. -/
theorem boundExpr_eq_sparseBoundExpr (rows : List (Row × Nat))
    (E : List Edge) (D : Int) :
    boundExpr rows E D = sparseBoundExpr rows E D := by
  unfold boundExpr sparseBoundExpr slackBound
  congr 1
  apply sum_congr
  intro e _
  rw [sparseFun_eq_denseA, ← acoef_eq_denseA]

/-- Touch census: at most 3 point updates per row.  At the stored
census (1,197,723 shift / 670,303 pair / 47,544 matching) that is
3,878,684 touches vs 961,400 · 1,915,570 = 1,841,628,998,000 dense
coefficient operations (`ctrl_sparse_census`). -/
theorem sparse_touches_le (rows : List (Row × Nat)) :
    (rows.map fun r => (rowTerms r.1).length).sum ≤ 3 * rows.length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h := rowTerms_length_le r.1
      omega

theorem ctrl_sparse_census :
    2 * 1197723 + 2 * 670303 + 3 * 47544 = 3878684
      ∧ 961400 * 1915570 = 1841628998000
      ∧ 1197723 + 670303 + 47544 = 1915570 := by
  decide


/-- Boundary control: `B = D * 591262` does not satisfy the strict
hypothesis (rejected); `B = D * 591262 - 1` does (accepted).  At the
stored certificate's `D = 2048` the margin is exactly 1554. -/
theorem ctrl_stored_boundary :
    ¬ ((2048 : Int) * 591262 < 2048 * 591262)
      ∧ (2048 : Int) * 591262 - 1 < 2048 * 591262
      ∧ 2048 * 591262 - 1210903022 = 1554 := by
  omega

/-- Falsifier control (dropped row): on the one-variable list
`[ctrlβ]` at `D = 2`, the single shift row `x_ctrlβ - x_ctrlC ≤ 0`
with weight 2 gives bound `0`; dropping it gives bound `2`.  Rows are
load-bearing — the bound hypothesis cannot be checked on a truncated
row list. -/
theorem ctrl_dropped_row :
    boundExpr [(Row.shift ctrlβ ctrlC, 2)] [ctrlβ] 2 = 0
      ∧ boundExpr [] [ctrlβ] 2 = 2 := by
  have hne : ctrlβ ≠ ctrlC := by
    intro h
    have h0 := congrFun h 0
    exact (by decide : ¬ (3 : Nat) = 0) h0
  constructor
  · unfold boundExpr Rhs Acoef coeff
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [pt_self, pt_of_ne hne]
    show (2 : Int) * 0 + 0 + (max 0 (2 - (2 * (1 - 0) + 0)) + 0) = 0
    omega
  · simp only [boundExpr, Rhs, Acoef, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    decide

/-- Falsifier control (support cannot be dropped): the canonical pair
row at `ctrlC` is valid, but `β(ctrlC) = ctrlβ ≥ τ` is threshold, so
`StoredOK` correctly rejects it — non-thresholdness of `β(c)` is a
real per-row obligation for the 670,303 stored pair rows. -/
theorem ctrl_stored_pair_threshold_rejected :
    ¬ StoredOK (.pair ctrlC ctrlC_valid 1) := by
  intro h
  obtain ⟨_, hβNT⟩ := h
  rw [ctrl_compSeq_beta.1] at hβNT
  apply hβNT
  intro k
  have hk := k.isLt
  have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3
      ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 := by omega
  unfold tau ctrlβ
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-! ### Controls for the general-r compression mechanism -/

/-- Concrete 2-edge `(x, y)`. -/
def gctrlEdge (x y : Nat) : GEdge 2 :=
  fun k => match k.val with | 0 => x | _ => y

/-- Boundary: an edge containing both `i` and `i+1` is fixed by `τ_i`. -/
theorem ctrl_gswap_fixed_both :
    gswap 0 (gctrlEdge 0 1) = gctrlEdge 0 1 :=
  gswap_eq_self_fixed (Or.inl ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩)

/-- Boundary: an edge containing neither `i` nor `i+1` is fixed. -/
theorem ctrl_gswap_fixed_neither :
    gswap 0 (gctrlEdge 2 3) = gctrlEdge 2 3 := by
  apply gswap_eq_self_fixed
  right
  constructor <;> rintro ⟨k, hk⟩ <;>
    · have hk2 : gctrlEdge 2 3 k = 2 ∨ gctrlEdge 2 3 k = 3 := by
        unfold gctrlEdge
        by_cases h : k.val = 0 <;> simp [h]
      omega

/-- Falsifier family for arbitrary componentwise swaps:
`{(5,6), (2,5), (3,6)}` has no 3-matching, but replacing `(5,6)` by
the componentwise-smaller `(0,1)` in one jump creates one.  This is
why the proof compresses adjacently and globally, never by a single
arbitrary swap. -/
def gctrlF : GEdge 2 → Prop := fun a =>
  a = gctrlEdge 5 6 ∨ a = gctrlEdge 2 5 ∨ a = gctrlEdge 3 6

theorem ctrl_gctrlF_no_three : GNoThree gctrlF := by
  intro a b c ha hb hc hab hac hbc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
      | exact hab 0 0 rfl
      | exact hab 0 1 rfl
      | exact hab 1 0 rfl
      | exact hab 1 1 rfl
      | exact hac 0 0 rfl
      | exact hac 0 1 rfl
      | exact hac 1 0 rfl
      | exact hac 1 1 rfl
      | exact hbc 0 0 rfl
      | exact hbc 0 1 rfl
      | exact hbc 1 0 rfl
      | exact hbc 1 1 rfl

theorem gctrlEdge_mem (x y : Nat) (k : Fin 2) :
    gctrlEdge x y k = x ∨ gctrlEdge x y k = y := by
  unfold gctrlEdge
  by_cases hk0 : k.val = 0 <;> simp [hk0]

theorem gapart_gctrlEdge {x y x' y' : Nat}
    (h : x ≠ x' ∧ x ≠ y' ∧ y ≠ x' ∧ y ≠ y') :
    GApart (gctrlEdge x y) (gctrlEdge x' y') := by
  intro k l heq
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases gctrlEdge_mem x y k with hk | hk <;>
    rcases gctrlEdge_mem x' y' l with hl | hl <;> omega

theorem ctrl_arbitrary_swap_creates_matching :
    ¬ GNoThree (fun a => a = gctrlEdge 0 1 ∨ a = gctrlEdge 2 5
      ∨ a = gctrlEdge 3 6) := by
  intro hm
  exact hm (a := gctrlEdge 0 1) (b := gctrlEdge 2 5)
    (c := gctrlEdge 3 6) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl))
    (gapart_gctrlEdge ⟨by omega, by omega, by omega, by omega⟩)
    (gapart_gctrlEdge ⟨by omega, by omega, by omega, by omega⟩)
    (gapart_gctrlEdge ⟨by omega, by omega, by omega, by omega⟩)

/-- Positive control: adjacent compression of the falsifier family
keeps the no-3-matching property (instance of `gcompress_noThree`). -/
theorem ctrl_gcompress_preserves :
    GNoThree (gcompress 4 gctrlF) :=
  gcompress_noThree ctrl_gctrlF_no_three


#print axioms shift_valid
#print axioms threshold_valid
#print axioms pair_valid
#print axioms matching_valid
#print axioms row_sum_le
#print axioms certificate_lemma
#print axioms checker_bound
#print axioms scaled_full_bound
#print axioms star_no_three
#print axioms ctrl_pair_row_valid
#print axioms ctrl_pair_row_invalid
#print axioms ctrl_threshold_boundary

#print axioms canonical_pair_validRow_comp
#print axioms canonical_pair_valid_comp
#print axioms beta_comp_valid
#print axioms pair_row_of_comp_support
#print axioms compList_length
#print axioms compSeq_coverage
#print axioms sum_E_eq_sum_All
#print axioms family_bound_of_complete
#print axioms ctrl_compSeq_beta
#print axioms ctrl_canonical_invalid
#print axioms ctrl_alpha_lt_beta
#print axioms mem_combos
#print axioms combos_nodup
#print axioms mem_allEdges_iff
#print axioms allEdges_nodup
#print axioms mem_eEdges_iff
#print axioms eEdges_nodup
#print axioms pair_row_support_eEdges
#print axioms family_bound_concrete
#print axioms ctrl_tau_mem_all_not_e
#print axioms ctrl_ctrlC_mem_eEdges
#print axioms ctrl_invalid_not_mem
#print axioms acoef_shiftPath
#print axioms diamond_acoef
#print axioms diamond_bound_invariant
#print axioms shiftPath_valid
#print axioms pair_star
#print axioms ctrl_diamond
#print axioms gswap_gswap
#print axioms gvalid_gswap
#print axioms gcompress_noThree
#print axioms gcompress_size
#print axioms gcompress_potential_lt
#print axioms gexists_nontrivial_of_not_shifted
#print axioms gshifted_maximizer
#print axioms gbound_of_shifted_bound
#print axioms gmatching_bound_general_r
#print axioms shifted_maximizer_r8
#print axioms family_bound_concrete_unshifted
#print axioms storedRow_valid_support
#print axioms family_bound_stored_unshifted
#print axioms ctrl_stored_boundary
#print axioms ctrl_dropped_row
#print axioms ctrl_stored_pair_threshold_rejected
#print axioms ctrl_gswap_fixed_both
#print axioms ctrl_gswap_fixed_neither
#print axioms ctrl_gctrlF_no_three
#print axioms ctrl_arbitrary_swap_creates_matching
#print axioms ctrl_gcompress_preserves
#print axioms sparseFun_eq_denseA
#print axioms slackBound_sparseFun_eq_denseA
#print axioms applyTerms_of_not_mem
#print axioms sparseFun_eq_zero_of_not_mem
#print axioms edgeDecidableEq
#print axioms coeff_eq_termSum
#print axioms acoef_eq_denseA
#print axioms boundExpr_eq_sparseBoundExpr
#print axioms sparse_touches_le
#print axioms ctrl_positive_duplicate
#print axioms ctrl_dropped_term_falsifier
#print axioms ctrl_sparse_census

/-! ## StoredOK chunk importer probe (kernel throughput)

Exact interface for discharging hypothesis (i) of
`family_bound_stored_unshifted` by kernel `decide` over packed
chunks of the actual stored certificate, mirroring the Kleitman
e21 chunk probe (#207).  `storedOKB` is the boolean form of
`StoredOK`; `storedOK_of_storedOKB` is its soundness lemma, so a
chunk of packed rows passing `packedRowOKB` yields `StoredOK` for
every decoded row.  Packed edge = base-25 digits of the increasing
enumeration.  This section proves the interface plus a stratified
chunk probe below; it does NOT discharge `StoredOK` for all
1,915,570 rows and does NOT kernel-evaluate `B`. -/

/-- Boolean validity: entries `< 25`, strictly increasing. -/
def validB (e : Edge) : Bool :=
  ((List.finRange 8).all fun k => decide (e k < 25))
    && ((List.finRange 8).all fun k =>
      (List.finRange 8).all fun l => decide (k.val < l.val → e k < e l))

theorem valid_of_validB {e : Edge} (h : validB e = true) : Valid e := by
  unfold validB at h
  rw [Bool.and_eq_true] at h
  constructor
  · intro k
    have := List.all_eq_true.mp h.1 k (List.mem_finRange k)
    exact of_decide_eq_true this
  · intro k l hkl
    have h1 := List.all_eq_true.mp h.2 k (List.mem_finRange k)
    have h2 := List.all_eq_true.mp h1 l (List.mem_finRange l)
    exact of_decide_eq_true h2 hkl

/-- Boolean componentwise `≤`. -/
def leB (a b : Edge) : Bool :=
  (List.finRange 8).all fun k => decide (a k ≤ b k)

theorem le_of_leB {a b : Edge} (h : leB a b = true) (k : Fin 8) :
    a k ≤ b k :=
  of_decide_eq_true (List.all_eq_true.mp h k (List.mem_finRange k))

/-- Boolean disjointness. -/
def apartB (a b : Edge) : Bool :=
  (List.finRange 8).all fun k =>
    (List.finRange 8).all fun l => decide (a k ≠ b l)

theorem apart_of_apartB {a b : Edge} (h : apartB a b = true) :
    Apart a b := by
  intro k l
  have h1 := List.all_eq_true.mp h k (List.mem_finRange k)
  exact of_decide_eq_true (List.all_eq_true.mp h1 l (List.mem_finRange l))

/-- Boolean form of `StoredOK`: exactly its facts, with `eEdges`
membership replaced by `validB ∧ nonThrB` (equivalent by
`mem_eEdges_iff`). -/
def storedOKB : StoredRow → Bool
  | .shift hi lo _ =>
      validB lo && leB lo hi && validB hi && nonThrB hi && nonThrB lo
  | .pair c hc _ => nonThrB c && nonThrB (betaOf (compSeq c hc))
  | .matching a b c _ =>
      apartB a b && apartB a c && apartB b c
        && validB a && nonThrB a && validB b && nonThrB b
        && validB c && nonThrB c

/-- Soundness: boolean check implies the `StoredOK` hypothesis of
`family_bound_stored_unshifted`. -/
theorem storedOK_of_storedOKB {s : StoredRow}
    (h : storedOKB s = true) : StoredOK s := by
  cases s with
  | shift hi lo w =>
      simp only [storedOKB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hlo, hle⟩, hhi⟩, hhiNT⟩, hloNT⟩ := h
      exact ⟨valid_of_validB hlo, le_of_leB hle,
        mem_eEdges_iff.mpr ⟨valid_of_validB hhi, nonThrB_iff.mp hhiNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validB hlo, nonThrB_iff.mp hloNT⟩⟩
  | pair c hc w =>
      simp only [storedOKB, Bool.and_eq_true] at h
      exact ⟨nonThrB_iff.mp h.1, nonThrB_iff.mp h.2⟩
  | matching a b c w =>
      simp only [storedOKB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, haNT⟩, hb⟩, hbNT⟩, hc⟩, hcNT⟩ := h
      exact ⟨apart_of_apartB hab, apart_of_apartB hac, apart_of_apartB hbc,
        mem_eEdges_iff.mpr ⟨valid_of_validB ha, nonThrB_iff.mp haNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validB hb, nonThrB_iff.mp hbNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validB hc, nonThrB_iff.mp hcNT⟩⟩

/-- Falsifier control: the threshold-`β` pair row is rejected by the
boolean check too (`ctrl_stored_pair_threshold_rejected` is the
`StoredOK` form). -/
theorem ctrl_storedOKB_pair_threshold_rejected :
    storedOKB (.pair ctrlC ctrlC_valid 1) = false := by decide

/-- Coordinate chain lemma: adjacent increases on `0..7` give all
pairwise increases below 8. -/
theorem chain_step (f : Nat → Nat)
    (h : f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 ∧ f 4 < f 5
      ∧ f 5 < f 6 ∧ f 6 < f 7)
    (i : Nat) (hi : i < 7) : f i < f (i + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | n + 7, h => omega

theorem chain_lt (f : Nat → Nat)
    (h : f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 ∧ f 4 < f 5
      ∧ f 5 < f 6 ∧ f 6 < f 7)
    (i j : Nat) (hij : i < j) (hj : j < 8) : f i < f j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => simpa using chain_step f h i (by omega)
  | succ d ih =>
      have h1 := ih (by omega)
      have h2 := chain_step f h (i + (d + 1)) (by omega)
      have he : i + (d + 1 + 1) = (i + (d + 1)) + 1 := by omega
      rw [he]; omega

/-- Every coordinate value is one of the eight literal coordinates. -/
theorem mem_coords (e : Edge) (k : Fin 8) :
    e k ∈ [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7] := by
  match k with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ => simp
  | ⟨4, _⟩ => simp
  | ⟨5, _⟩ => simp
  | ⟨6, _⟩ => simp
  | ⟨7, _⟩ => simp
  | ⟨n + 8, h⟩ => omega

/-- The eight digits of a packed edge (base 25). -/
abbrev Digits := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def digitsOfPacked (n : Nat) : Digits :=
  (n % 25, n / 25 % 25, n / 625 % 25, n / 15625 % 25,
   n / 390625 % 25, n / 9765625 % 25, n / 244140625 % 25,
   n / 6103515625 % 25)

def edgeOfDigits (d : Digits) : Edge :=
  fun k => match k.val with
    | 0 => d.1
    | 1 => d.2.1
    | 2 => d.2.2.1
    | 3 => d.2.2.2.1
    | 4 => d.2.2.2.2.1
    | 5 => d.2.2.2.2.2.1
    | 6 => d.2.2.2.2.2.2.1
    | _ => d.2.2.2.2.2.2.2

def digitsList (d : Digits) : List Nat :=
  [d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1,
   d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2]

theorem mem_digitsList (d : Digits) (k : Fin 8) :
    edgeOfDigits d k ∈ digitsList d :=
  mem_coords (edgeOfDigits d) k

/-- Digit validity: adjacent chain plus last digit `< 25`
(kernel-cheap form of `Valid`). -/
def validDigitsB (d : Digits) : Bool :=
  decide (d.1 < d.2.1) && decide (d.2.1 < d.2.2.1)
    && decide (d.2.2.1 < d.2.2.2.1) && decide (d.2.2.2.1 < d.2.2.2.2.1)
    && decide (d.2.2.2.2.1 < d.2.2.2.2.2.1)
    && decide (d.2.2.2.2.2.1 < d.2.2.2.2.2.2.1)
    && decide (d.2.2.2.2.2.2.1 < d.2.2.2.2.2.2.2)
    && decide (d.2.2.2.2.2.2.2 < 25)

/-- Digit at position `i` (positions `≥ 7` give the last digit). -/
def digitAt (d : Digits) (i : Nat) : Nat :=
  match i with
  | 0 => d.1
  | 1 => d.2.1
  | 2 => d.2.2.1
  | 3 => d.2.2.2.1
  | 4 => d.2.2.2.2.1
  | 5 => d.2.2.2.2.2.1
  | 6 => d.2.2.2.2.2.2.1
  | _ => d.2.2.2.2.2.2.2

theorem edgeOfDigits_eq_digitAt (d : Digits) (k : Fin 8) :
    edgeOfDigits d k = digitAt d k.val := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨n + 8, h⟩ => omega

theorem valid_of_validDigitsB {d : Digits}
    (h : validDigitsB d = true) : Valid (edgeOfDigits d) := by
  unfold validDigitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  constructor
  · intro k
    have hm := mem_digitsList d k
    simp only [digitsList, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> omega
  · intro k l hkl
    rw [edgeOfDigits_eq_digitAt, edgeOfDigits_eq_digitAt]
    exact chain_lt (digitAt d) ⟨h0, h1, h2, h3, h4, h5, h6⟩
      k.val l.val hkl l.isLt

def leDigitsB (a b : Digits) : Bool :=
  decide (a.1 ≤ b.1) && decide (a.2.1 ≤ b.2.1)
    && decide (a.2.2.1 ≤ b.2.2.1) && decide (a.2.2.2.1 ≤ b.2.2.2.1)
    && decide (a.2.2.2.2.1 ≤ b.2.2.2.2.1)
    && decide (a.2.2.2.2.2.1 ≤ b.2.2.2.2.2.1)
    && decide (a.2.2.2.2.2.2.1 ≤ b.2.2.2.2.2.2.1)
    && decide (a.2.2.2.2.2.2.2 ≤ b.2.2.2.2.2.2.2)

theorem le_of_leDigitsB {a b : Digits} (h : leDigitsB a b = true)
    (k : Fin 8) : edgeOfDigits a k ≤ edgeOfDigits b k := by
  unfold leDigitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨n + 8, h⟩ => omega

/-- Digit non-thresholdness: some digit below `τ` at its coordinate. -/
def nonThrDigitsB (d : Digits) : Bool :=
  decide (d.1 < 2) || decide (d.2.1 < 5) || decide (d.2.2.1 < 8)
    || decide (d.2.2.2.1 < 11) || decide (d.2.2.2.2.1 < 14)
    || decide (d.2.2.2.2.2.1 < 17) || decide (d.2.2.2.2.2.2.1 < 20)
    || decide (d.2.2.2.2.2.2.2 < 23)

theorem nonThreshold_of_nonThrDigitsB {d : Digits}
    (h : nonThrDigitsB d = true) : NonThreshold (edgeOfDigits d) := by
  unfold nonThrDigitsB at h
  intro hthr
  have h0 : 2 ≤ d.1 := hthr 0
  have h1 : 5 ≤ d.2.1 := hthr 1
  have h2 : 8 ≤ d.2.2.1 := hthr 2
  have h3 : 11 ≤ d.2.2.2.1 := hthr 3
  have h4 : 14 ≤ d.2.2.2.2.1 := hthr 4
  have h5 : 17 ≤ d.2.2.2.2.2.1 := hthr 5
  have h6 : 20 ≤ d.2.2.2.2.2.2.1 := hthr 6
  have h7 : 23 ≤ d.2.2.2.2.2.2.2 := hthr 7
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- Digit disjointness: every digit of `a` differs from every
digit of `b` (64 kernel-cheap equality checks). -/
def apartDigitsB (a b : Digits) : Bool :=
  (digitsList a).all fun x => (digitsList b).all fun y => decide (x ≠ y)

theorem apart_of_apartDigitsB {a b : Digits}
    (h : apartDigitsB a b = true) :
    Apart (edgeOfDigits a) (edgeOfDigits b) := by
  intro k l heq
  have h1 := List.all_eq_true.mp h _ (mem_digitsList a k)
  have h2 := List.all_eq_true.mp h1 _ (mem_digitsList b l)
  exact of_decide_eq_true h2 heq

/-- `β` digits from complement list (kernel-cheap form of
`betaOf (compSeq ·)`). -/
def betaDigits (d : Digits) : Digits :=
  let comp := (List.range 25).filter fun x => !(digitsList d).contains x
  (comp.getD 1 0, comp.getD 3 0, comp.getD 5 0, comp.getD 7 0,
   comp.getD 9 0, comp.getD 11 0, comp.getD 13 0, comp.getD 15 0)

theorem compList_edgeOfDigits (d : Digits) :
    compList (edgeOfDigits d)
      = (List.range 25).filter fun x => !(digitsList d).contains x := by
  unfold compList
  apply List.filter_congr
  intro x _
  by_cases hx : x ∈ digitsList d
  · have hcontains : (digitsList d).contains x = true :=
      List.contains_iff_mem.mpr hx
    rw [hcontains]
    simp only [Bool.not_true, decide_eq_false_iff_not]
    obtain ⟨k, hk⟩ : ∃ k, edgeOfDigits d k = x := by
      simp only [digitsList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
    intro hall
    exact hall k hk
  · have hcontains : (digitsList d).contains x = false := by
      simp [hx]
    rw [hcontains]
    simp only [Bool.not_false, decide_eq_true_eq]
    intro k heq
    exact hx (heq ▸ mem_digitsList d k)

theorem edgeOfDigits_betaDigits (d : Digits)
    (hc : Valid (edgeOfDigits d)) :
    edgeOfDigits (betaDigits d)
      = betaOf (compSeq (edgeOfDigits d) hc) := by
  funext k
  have hcomp : ∀ i : Nat, ∀ hi : i < 17,
      ((List.range 25).filter fun x => !(digitsList d).contains x).getD i 0
        = compSeq (edgeOfDigits d) hc ⟨i, hi⟩ := by
    intro i hi
    have h1 : ((List.range 25).filter
          fun x => !(digitsList d).contains x).getD i 0
        = (compList (edgeOfDigits d)).getD i 0 := by
      rw [compList_edgeOfDigits]
    have h2 : (compList (edgeOfDigits d)).getD i 0
        = compSeq (edgeOfDigits d) hc ⟨i, hi⟩ := by
      unfold compSeq
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < (compList (edgeOfDigits d)).length by
          rw [compList_length hc]; exact hi)]
    exact h1.trans h2
  match k with
  | ⟨0, _⟩ => exact hcomp 1 (by omega)
  | ⟨1, _⟩ => exact hcomp 3 (by omega)
  | ⟨2, _⟩ => exact hcomp 5 (by omega)
  | ⟨3, _⟩ => exact hcomp 7 (by omega)
  | ⟨4, _⟩ => exact hcomp 9 (by omega)
  | ⟨5, _⟩ => exact hcomp 11 (by omega)
  | ⟨6, _⟩ => exact hcomp 13 (by omega)
  | ⟨7, _⟩ => exact hcomp 15 (by omega)
  | ⟨n + 8, h⟩ => omega

/-- A packed stored row: `(kind, e₁, e₂, e₃, w)` with kind
0 = shift (hi, lo), 1 = pair (c), 2 = matching (a, b, c); unused
edge slots are 0.  This is the `cert_full.bin.gz` row content with
variable indices replaced by base-25 packed edges. -/
abbrev PackedRow := Nat × Nat × Nat × Nat × Nat

/-- Decode a packed row.  Pair rows need a validity proof; it is
supplied by the boolean check, with a dummy shift row on failure
(which `packedRowOKB` rejects). -/
def decodePackedRow (p : PackedRow) : StoredRow :=
  match p with
  | (0, hi, lo, _, w) =>
      .shift (edgeOfDigits (digitsOfPacked hi))
        (edgeOfDigits (digitsOfPacked lo)) w
  | (1, c, _, _, w) =>
      if h : validDigitsB (digitsOfPacked c) = true then
        .pair (edgeOfDigits (digitsOfPacked c))
          (valid_of_validDigitsB h) w
      else .shift (edgeOfDigits (digitsOfPacked c))
        (edgeOfDigits (digitsOfPacked c)) 0
  | (2, a, b, c, w) =>
      .matching (edgeOfDigits (digitsOfPacked a))
        (edgeOfDigits (digitsOfPacked b))
        (edgeOfDigits (digitsOfPacked c)) w
  | (_, _, _, _, _) =>
      .shift (edgeOfDigits (digitsOfPacked 0))
        (edgeOfDigits (digitsOfPacked 0)) 0

/-- Per-kind digit checks, taking decoded digit tuples so each
packed edge is decoded once per row. -/
def shiftOKB (hiD loD : Digits) (w : Nat) : Bool :=
  decide (0 < w) && validDigitsB loD && leDigitsB loD hiD
    && validDigitsB hiD && nonThrDigitsB hiD && nonThrDigitsB loD

def pairOKB (cD : Digits) (w : Nat) : Bool :=
  decide (0 < w) && validDigitsB cD && nonThrDigitsB cD
    && nonThrDigitsB (betaDigits cD)

def matchingOKB (aD bD cD : Digits) (w : Nat) : Bool :=
  decide (0 < w) && validDigitsB aD && validDigitsB bD
    && validDigitsB cD && apartDigitsB aD bD && apartDigitsB aD cD
    && apartDigitsB bD cD && nonThrDigitsB aD && nonThrDigitsB bD
    && nonThrDigitsB cD

/-- Boolean check on a packed row, digit form: exactly the
`StoredOK` facts of the decode, computed on digit tuples. -/
def packedRowOKB (p : PackedRow) : Bool :=
  match p with
  | (0, hi, lo, _, w) =>
      shiftOKB (digitsOfPacked hi) (digitsOfPacked lo) w
  | (1, c, _, _, w) => pairOKB (digitsOfPacked c) w
  | (2, a, b, c, w) =>
      matchingOKB (digitsOfPacked a) (digitsOfPacked b)
        (digitsOfPacked c) w
  | _ => false

theorem storedOK_of_packedRowOKB {p : PackedRow}
    (h : packedRowOKB p = true) : StoredOK (decodePackedRow p) := by
  obtain ⟨kind, e₁, e₂, e₃, w⟩ := p
  match kind, h with
  | 0, h =>
      simp only [packedRowOKB, shiftOKB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨-, hlo⟩, hle⟩, hhi⟩, hhiNT⟩, hloNT⟩ := h
      exact ⟨valid_of_validDigitsB hlo, le_of_leDigitsB hle,
        mem_eEdges_iff.mpr ⟨valid_of_validDigitsB hhi,
          nonThreshold_of_nonThrDigitsB hhiNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validDigitsB hlo,
          nonThreshold_of_nonThrDigitsB hloNT⟩⟩
  | 1, h =>
      simp only [packedRowOKB, pairOKB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hc⟩, hcNT⟩, hβNT⟩ := h
      have hdec : decodePackedRow (1, e₁, e₂, e₃, w)
          = .pair (edgeOfDigits (digitsOfPacked e₁))
            (valid_of_validDigitsB hc) w := by
        simp [decodePackedRow, hc]
      rw [hdec]
      refine ⟨nonThreshold_of_nonThrDigitsB hcNT, ?_⟩
      rw [← edgeOfDigits_betaDigits _ (valid_of_validDigitsB hc)]
      exact nonThreshold_of_nonThrDigitsB hβNT
  | 2, h =>
      simp only [packedRowOKB, matchingOKB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, haNT⟩, hbNT⟩,
        hcNT⟩ := h
      exact ⟨apart_of_apartDigitsB hab,
        apart_of_apartDigitsB hac,
        apart_of_apartDigitsB hbc,
        mem_eEdges_iff.mpr ⟨valid_of_validDigitsB ha,
          nonThreshold_of_nonThrDigitsB haNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validDigitsB hb,
          nonThreshold_of_nonThrDigitsB hbNT⟩,
        mem_eEdges_iff.mpr ⟨valid_of_validDigitsB hc,
          nonThreshold_of_nonThrDigitsB hcNT⟩⟩
  | n + 3, h => simp [packedRowOKB] at h

/-- Chunk form: every packed row in a chunk passing the boolean
check decodes to a `StoredOK` row — the exact per-chunk obligation
for hypothesis (i) of `family_bound_stored_unshifted`. -/
theorem storedOK_chunk {chunk : List PackedRow}
    (h : (chunk.all packedRowOKB) = true) :
    ∀ s ∈ chunk.map decodePackedRow, StoredOK s := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact storedOK_of_packedRowOKB (List.all_eq_true.mp h p hp)

/-- Chunk-split for the bound: slack over `E₁ ++ E₂` is slack over
`E₁` plus the `E₂` slack sum, so `B` can be certified chunkwise
over the 961,400 variables once coefficients are chunk-local. -/
theorem slackBound_append {α : Type} (rhs : Int) (A : α → Int)
    (E₁ E₂ : List α) (D : Int) :
    slackBound rhs A (E₁ ++ E₂) D
      = slackBound rhs A E₁ D
        + (E₂.map fun e => max 0 (D - A e)).sum := by
  unfold slackBound
  rw [List.map_append, List.sum_append]
  omega

#print axioms storedOK_of_storedOKB
#print axioms storedOK_of_packedRowOKB
#print axioms storedOK_chunk
#print axioms slackBound_append
#print axioms acoef_append
#print axioms rhs_append

/-! ### Stratified chunk probe: 3,000 actual stored rows

Stride sample of `cert_full.bin.gz` proportional to the kind census
(shift 1,876 / pair 1,050 / matching 74 of 3,000; full census
1,197,723 / 670,303 / 47,544), generated and independently checked
by `pack_storedok_probe.py`.  Kernel `decide +kernel` discharges
`packedRowOKB` for every row, hence `StoredOK` for every decoded
row by `storedOK_chunk`.  This is a throughput probe for hypothesis
(i) of `family_bound_stored_unshifted`, not the full discharge:
1,915,570 rows remain, and `B` is not kernel-evaluated here. -/

-- BEGIN GENERATED CHUNK (pack_storedok_probe.py)
set_option maxRecDepth 1000000 in
def storedOKProbeChunk : List PackedRow :=
  [(0,56691063775,56446923150,0,118),
   (0,88487938775,88478173150,0,9),
   (0,133117251275,133117235650,0,12426),
   (0,150031313775,150031298150,0,683),
   (0,95060985650,94816845025,0,4),
   (0,95061766900,95061376275,0,48),
   (0,152200438775,152190673150,0,621),
   (0,144153954400,143909813775,0,731),
   (0,133207079400,133197313775,0,842),
   (0,145678563775,139575048150,0,294),
   (0,136779361275,136779360650,0,78),
   (0,94582095650,94582095025,0,69),
   (0,117990704400,117990688775,0,134),
   (0,145363751275,145363735650,0,208),
   (0,144856329400,144856313775,0,395),
   (0,88225845025,87981704400,0,69),
   (0,106800845025,106800454400,0,190),
   (0,132943423150,126839907525,0,54),
   (0,132954360650,132953970025,0,6),
   (0,133218814400,133218813775,0,321),
   (0,144387188775,144143048150,0,606),
   (0,113127814400,113127813775,0,72),
   (0,151995391900,151995001275,0,2767),
   (0,132708283150,132708282525,0,18),
   (0,150746173150,150502032525,0,187),
   (0,139594610650,139594220025,0,3888),
   (0,133228985650,132984845025,0,2096),
   (0,145676657525,139573141900,0,620),
   (0,150999314400,150999313775,0,26),
   (0,150286813775,144183298150,0,33),
   (0,144418455025,144418454400,0,13),
   (0,144927438775,138823923150,0,600),
   (0,101204407525,95100891900,0,161),
   (0,119515360650,119515345025,0,29),
   (0,151527454400,145423938775,0,3),
   (0,114165735650,114165345025,0,36),
   (0,125863017525,125863016900,0,23),
   (0,144437626900,144437626275,0,15),
   (0,132739188775,126635673150,0,239),
   (0,150990376275,144886860650,0,3),
   (0,126869673775,126869673150,0,15),
   (0,139605220025,139595454400,0,601),
   (0,120503282525,120502891900,0,4),
   (0,152321642525,152321641900,0,180),
   (0,145425954400,139322438775,0,622),
   (0,145953313775,145709173150,0,875),
   (0,126881470650,126881470025,0,164),
   (0,145089908150,145080142525,0,5471),
   (0,131466861275,131457095650,0,4),
   (0,148996564400,148996548775,0,733),
   (0,151486798775,151486783150,0,2236),
   (0,144143814400,144143423775,0,525),
   (0,88469986300,88469986275,0,20),
   (0,144886392525,144876626900,0,635),
   (0,131957486275,131957095650,0,2),
   (0,152025845675,152025845650,0,165),
   (0,132964533150,132964517525,0,449),
   (0,137766096275,137766095650,0,77),
   (0,119992658775,119992658150,0,50),
   (0,136809845650,136809455025,0,64),
   (0,126614158150,126614142525,0,136),
   (0,113665314400,113655548775,0,19),
   (0,120257501925,120257501900,0,45),
   (0,152308674400,152308673775,0,539),
   (0,151791876900,145688361275,0,11),
   (0,81877830025,81868064400,0,6),
   (0,120530564400,120530173775,0,158),
   (0,126370423775,126370408150,0,170),
   (0,132201267525,132191501900,0,23),
   (0,144174705025,143930564400,0,23),
   (0,145435642525,139332126900,0,194),
   (0,132210658150,132210267525,0,25),
   (0,144925517525,144925501900,0,41),
   (0,152006361275,151996595650,0,924),
   (0,133218861275,132974720650,0,137),
   (0,126878643150,126878642525,0,420),
   (0,107563017525,101459501900,0,60),
   (0,151040751900,144937236275,0,6),
   (0,139300923775,133197408150,0,199),
   (0,138813423775,138803658150,0,91),
   (0,139088424400,139088423775,0,60),
   (0,132954455025,132954064400,0,27),
   (0,151803283175,151803283150,0,40),
   (0,132974001900,126870486275,0,340),
   (0,151020892550,151020892525,0,1),
   (0,151813861300,151813861275,0,759),
   (0,132994361900,132994361275,0,35),
   (0,100910627525,100900861900,0,73),
   (0,126848127525,126603986900,0,57),
   (0,126848518150,126604377525,0,175),
   (0,149525080650,149515315025,0,7239),
   (0,151537190025,145433674400,0,24),
   (0,151548127525,145444611900,0,51),
   (0,100432518175,100432518150,0,47),
   (0,120491112525,120491111900,0,35),
   (0,131448549400,131448533775,0,20),
   (0,152249315025,152239549400,0,1123),
   (0,107806346300,107806346275,0,98),
   (0,139066502550,139066502525,0,49),
   (0,151254783800,151254783775,0,5),
   (0,152290721275,152046580650,0,228),
   (0,151009096275,144905580650,0,3),
   (0,120003643150,120003627525,0,3),
   (0,138588002550,138588002525,0,7),
   (0,132221986900,131977846275,0,45),
   (0,144154033775,143909893150,0,108),
   (0,145638799425,145638799400,0,11),
   (0,144429033775,144428643150,0,17),
   (0,139606377525,139596611900,0,82),
   (0,144428268175,144428268150,0,31),
   (0,152300143150,152056002525,0,397),
   (0,119760705650,119516565025,0,9),
   (0,139576721275,139332580650,0,1323),
   (0,132486111900,126382596275,0,32),
   (0,139341596275,133238080650,0,5444),
   (0,151783424400,151773658775,0,521),
   (0,88469628150,82366112525,0,152),
   (0,139251284400,139251268775,0,3223),
   (0,137825878150,137816112525,0,16),
   (0,126107909425,126107909400,0,17),
   (0,114175503150,114175487525,0,3928),
   (0,119485659425,119485659400,0,25),
   (0,139075503175,139075503150,0,75),
   (0,95101284425,95101284400,0,42),
   (0,145873550025,145873159400,0,7459),
   (0,144945815650,144936050025,0,42),
   (0,138589956275,138589565650,0,820),
   (0,139329815650,133226300025,0,3),
   (0,132992315650,126888800025,0,104),
   (0,145903643775,145893878150,0,2912),
   (0,150765768775,144662253150,0,22),
   (0,151801331275,151801315650,0,996),
   (0,151802878150,145699362525,0,400),
   (0,133237268775,132993128150,0,132),
   (0,132231425025,132221659400,0,313),
   (0,145680253150,139576737525,0,920),
   (0,145456440650,139352925025,0,650),
   (0,152058034400,151813893775,0,126),
   (0,144163785025,144163394400,0,32),
   (0,139320425650,139320035025,0,9),
   (0,126381363150,126371597525,0,41),
   (0,151294660025,151294644400,0,43),
   (0,88743878800,88743878775,0,93),
   (0,119984519400,119984503775,0,30),
   (0,107299347525,107055206900,0,19),
   (0,151782160650,151782160025,0,5),
   (0,139586472525,139586456900,0,1098),
   (0,137827097525,137826706900,0,30),
   (0,138843113150,138833347525,0,41),
   (0,120277894400,114174378775,0,78),
   (0,138843910025,138834144400,0,1758),
   (0,152007597525,152007206900,0,1771),
   (0,133237691275,132993550650,0,969),
   (0,151559191275,151558800650,0,3),
   (0,152067831900,152067441275,0,335),
   (0,144652473150,144642707525,0,25),
   (0,151801691900,151801301275,0,158),
   (0,145445441900,139341926275,0,859),
   (0,139076317525,139076316900,0,12),
   (0,150795848150,144692332525,0,58),
   (0,138315004400,138305238775,0,121),
   (0,132739613775,126636098150,0,1683),
   (0,139097051275,139096660650,0,902),
   (0,144429098150,144184957525,0,1598),
   (0,139351379425,139351379400,0,1145),
   (0,152311582525,152311566900,0,100),
   (0,131723192525,131713426900,0,1489),
   (0,139604458150,139604442525,0,96),
   (0,101195864425,101195864400,0,1201),
   (0,151772426900,145668911275,0,725),
   (0,138844301925,138844301900,0,161),
   (0,145669317525,139565801900,0,926),
   (0,152046676900,152046286275,0,139),
   (0,151559192525,151558801900,0,54),
   (0,152312364400,152311973775,0,144),
   (0,145659146275,139555630650,0,2131),
   (0,152057990025,152057974400,0,150),
   (0,139595880650,139595490025,0,1016),
   (0,138844349400,138844333775,0,73),
   (0,133229130650,132984990025,0,3531),
   (0,139350568800,139350568775,0,1781),
   (0,152322053175,152322053150,0,6),
   (0,145963865675,145963865650,0,223),
   (0,151803350025,145699834400,0,195),
   (0,133218553775,133208788150,0,13),
   (0,151539663150,145436147525,0,167),
   (0,120025210675,120025210650,0,230),
   (0,151804132550,151804132525,0,39),
   (0,152301414400,152291648775,0,128),
   (0,152302228150,152058087525,0,166),
   (0,130705533175,130705142550,0,2),
   (0,113654751925,113654361300,0,5),
   (0,126301236301,126301236300,0,27),
   (0,94817251926,94817251925,0,177),
   (0,152268439425,152268423800,0,3216),
   (0,145423111300,139319595675,0,964),
   (0,145687173800,139583658175,0,389),
   (0,139525845676,139525845675,0,74),
   (0,145952017551,145952017550,0,1468),
   (0,126891080051,126891080050,0,12325),
   (0,145120001925,145119611300,0,444),
   (0,136809845675,136809455050,0,74),
   (0,151282111300,145178595675,0,30),
   (0,145423126925,139319611300,0,22),
   (0,125609455051,125609455050,0,91),
   (0,150034065050,150034064425,0,1195),
   (0,133228595675,133218830050,0,725),
   (0,101184470676,101184470675,0,51),
   (0,131214158176,131214158175,0,51),
   (0,131722361301,131722361300,0,22),
   (0,151283298801,151283298800,0,17),
   (0,132963768175,132963767550,0,41),
   (0,145933705050,145933689425,0,601),
   (0,95100892550,95091126925,0,31),
   (0,113655970676,113655970675,0,74),
   (0,132474721300,132474720675,0,7),
   (0,145405190050,145405189425,0,202),
   (0,133248549425,133248548800,0,235),
   (0,152259502550,152259501925,0,798),
   (0,113891142551,113891142550,0,51),
   (0,151811455050,145707939425,0,451),
   (0,139352861925,139352861300,0,1574),
   (0,107309126926,107309126925,0,144),
   (0,132973580675,132973580050,0,109),
   (0,152037642551,152037642550,0,1),
   (0,131977502550,131977501925,0,27),
   (0,145709142550,139605626925,0,3213),
   (0,132232205050,132231814425,0,49),
   (0,132222064425,131977923800,0,1708),
   (0,152068548801,152068548800,0,633),
   (0,152271705675,152271705050,0,36),
   (0,81857893176,81857893175,0,31),
   (0,95070783825,95070783800,0,36),
   (0,151799690050,151799299425,0,3389),
   (0,119504768200,119504768175,0,42),
   (0,119729768176,119729768175,0,21),
   (0,106546565075,106546565050,0,32),
   (0,139554377575,139554377550,0,33),
   (0,145658283801,145658283800,0,33),
   (0,107797752550,107797736925,0,12),
   (0,133218830675,133218440050,0,443),
   (0,149016893175,149016502550,0,11540),
   (0,150510643175,150266502550,0,3),
   (0,94573533825,94573533800,0,76),
   (0,101194627551,101194627550,0,83),
   (0,143900096300,143655955675,0,1287),
   (0,139573924425,139329783800,0,143),
   (0,132992284425,132992283800,0,128),
   (0,139311424425,139301658800,0,248),
   (0,145191502550,144947361925,0,5040),
   (0,107561830675,101458315050,0,60),
   (0,132933315675,132933315050,0,5),
   (0,139291127550,133187611925,0,26),
   (0,133188408800,133188393175,0,483),
   (0,151539174425,145435658800,0,2044),
   (0,152064580675,152064190050,0,2089),
   (0,151302861925,145199346300,0,11),
   (0,126870065050,126870049425,0,10),
   (0,145455986925,139352471300,0,2956),
   (0,120482955676,120482955675,0,19),
   (0,151528268175,145424752550,0,40),
   (0,145709908800,139606393175,0,7090),
   (0,120532580675,120532190050,0,849),
   (0,145964221300,145954455675,0,357),
   (0,145923612550,145923611925,0,6),
   (0,139351362550,139351361925,0,2579),
   (0,145700205675,139596690050,0,4626),
   (0,69416893800,63313378175,0,75),
   (0,139563378175,139319237550,0,105),
   (0,139017284425,138773143800,0,61),
   (0,150541112550,144437596925,0,65),
   (0,151547753175,145444237550,0,65),
   (0,76018862551,76018862550,0,105),
   (0,101448550675,101448550050,0,154),
   (0,106800893800,106800503175,0,2),
   (0,145697378175,145696987550,0,649),
   (0,144663003175,144662612550,0,607),
   (0,126880190675,126636050050,0,1221),
   (0,120238018801,120238018800,0,13),
   (0,120257941300,120257940675,0,17),
   (0,150541925050,150532159425,0,17),
   (0,132994659425,126891143800,0,5335),
   (0,126352096925,126342331300,0,1019),
   (0,145932565675,145688425050,0,3302),
   (0,119506409425,119262268800,0,88),
   (0,151509143800,145405628175,0,235),
   (0,132465800050,126362284425,0,49),
   (0,145455253176,145455253175,0,2),
   (0,152272065675,152027925050,0,1420),
   (0,132984987551,132984987550,0,9),
   (0,131214566300,131214175675,0,9),
   (0,132445035075,132445035050,0,180),
   (0,144418097550,144418081925,0,10),
   (0,152045425675,145941910050,0,624),
   (0,151304410050,145200894425,0,2046),
   (0,139525128800,139515363175,0,558),
   (0,126332160051,126332160050,0,124),
   (0,144418488800,144418488175,0,35),
   (0,144429035050,144184894425,0,39),
   (0,151804050675,151804035050,0,387),
   (0,120482972550,120482956925,0,320),
   (0,152289988175,152045847550,0,1986),
   (0,152321238175,152311472550,0,536),
   (0,132973597550,132729456925,0,2041),
   (0,145963831925,145963441300,0,4186),
   (0,120025175675,113921660050,0,926),
   (0,139350972551,139350972550,0,2),
   (0,151051378800,151050988175,0,458),
   (0,132995175675,126891660050,0,1433),
   (0,126634895050,126634504425,0,692),
   (0,151732941925,145629426300,0,2045),
   (0,120513020050,120268879425,0,1606),
   (0,126820457550,126576316925,0,95),
   (0,138081004425,138080613800,0,73),
   (0,126870457551,126870457550,0,4),
   (0,126352114425,126352113800,0,75),
   (0,144917348175,144673207550,0,404),
   (0,132456035675,132211895050,0,2331),
   (0,139605270050,139605254425,0,2193),
   (0,152300582550,152056441925,0,2035),
   (0,145456457550,139352941925,0,1823),
   (0,126820458176,126820458175,0,3105),
   (0,150766551925,150766161300,0,827),
   (0,138833348800,138589208175,0,348),
   (0,132211489425,132201723800,0,331),
   (0,151791958175,145688442550,0,2031),
   (0,152067364425,152067348800,0,340),
   (0,150796661300,144693145675,0,213),
   (0,145181442550,139077926925,0,4058),
   (0,151559192550,145455676925,0,2034),
   (0,152068630075,152068630050,0,342),
   (0,133237271300,132993130675,0,1591),
   (0,151803677550,145700161925,0,2036),
   (0,145679474425,139575958800,0,4061),
   (0,132993943175,126890427550,0,1603),
   (0,139342786926,139342786925,0,2),
   (0,138315412550,138071271925,0,305),
   (0,120523225050,120513459425,0,118),
   (0,139595116300,139595115675,0,2),
   (0,144937709425,144693568800,0,1461),
   (0,152322115675,152312350050,0,425),
   (0,132984960050,126881444425,0,774),
   (0,139342413800,139342413175,0,91),
   (0,145924429425,145924038800,0,2607),
   (0,152322523175,152322507550,0,308),
   (0,152058086300,145954570675,0,1257),
   (0,118488752575,118478986950,0,59),
   (0,151252424450,145148908825,0,27),
   (0,132922736950,126819221325,0,79),
   (0,119505174450,119505158825,0,46),
   (0,132737971325,126634455700,0,304),
   (0,151518049450,145414533825,0,36),
   (0,139566096326,139566096325,0,334),
   (0,150725877575,150725486950,0,771),
   (0,145198533825,145198143200,0,392),
   (0,145149705701,145149705700,0,59),
   (0,114144236950,113900096325,0,162),
   (0,126361424451,126361424450,0,1694),
   (0,113901268200,113657127575,0,60),
   (0,152271190075,152261424450,0,79),
   (0,126087221325,125843080700,0,111),
   (0,144398549450,144398158825,0,44),
   (0,113402846325,113402455700,0,8),
   (0,114164580700,114164565075,0,369),
   (0,151548158825,145444643200,0,2047),
   (0,101429424450,101185283825,0,372),
   (0,139047002575,139037236950,0,150),
   (0,151303252575,145199736950,0,2048),
   (0,133247784450,133247783825,0,129),
   (0,144437643825,144437643200,0,38),
   (0,145951721325,145951705700,0,95),
   (0,120279049451,120279049450,0,1),
   (0,144428283825,144184143200,0,1126),
   (0,133237658825,132993518200,0,3),
   (0,132475565075,126372049450,0,3),
   (0,126627128200,126627127575,0,4),
   (0,145689252575,139585736950,0,10168),
   (0,151295533825,151295518200,0,36),
   (0,152312736951,152312736950,0,8),
   (0,100686425076,100686425075,0,22),
   (0,132971581325,126868065700,0,27),
   (0,114134081326,114134081325,0,22),
   (0,126820018826,126820018825,0,1643),
   (0,107054784451,107054784450,0,40),
   (0,113900878225,113900878200,0,31),
   (0,152319237576,152319237575,0,19),
   (0,145700112575,145700096950,0,138),
   (0,150745425700,150745425075,0,29),
   (0,143900112575,143655971950,0,701),
   (0,138821987575,138577846950,0,849),
   (0,151273550075,145170034450,0,40),
   (0,139047768825,132944253200,0,379),
   (0,139322378200,133218862575,0,745),
   (0,132220440700,126116925075,0,958),
   (0,133207550075,133207159450,0,4200),
   (0,126860284450,126616143825,0,2171),
   (0,133248956325,133239190700,0,762),
   (0,94848206325,94848190700,0,68),
   (0,120268503200,120024362575,0,4117),
   (0,133238425075,132994284450,0,1),
   (0,131723596975,131723596950,0,2566),
   (0,145953284450,145952893825,0,6759),
   (0,145649800075,145649784450,0,12),
   (0,152322440701,152322440700,0,3),
   (0,114165831326,114165831325,0,2635),
   (0,132995143825,126891628200,0,2142),
   (0,149768863200,149524722575,0,2017),
   (0,94838003825,94837613200,0,33),
   (0,151976675700,151966910075,0,561),
   (0,126361831950,126117691325,0,43),
   (0,133208316325,132964175700,0,2042),
   (0,145944644451,145944644450,0,2),
   (0,144681769450,144681378825,0,78),
   (0,151527472575,145423956950,0,2045),
   (0,138588800700,138579035075,0,6075),
   (0,139088019450,132984503825,0,2092),
   (0,150775535075,144672019450,0,2047),
   (0,145189988225,145189988200,0,785),
   (0,151802097575,145698581950,0,2035),
   (0,107309144475,107309144450,0,415),
   (0,138569691326,138569691325,0,34),
   (0,144174785075,143930644450,0,1),
   (0,138335723200,138335722575,0,607),
   (0,152007222575,145903706950,0,118),
   (0,150797081950,150796691325,0,4),
   (0,132995144450,126891628825,0,300),
   (0,139271223200,133167707575,0,469),
   (0,107816535700,107806770075,0,749),
   (0,126118098200,120014582575,0,7692),
   (0,151548957575,145445441950,0,2036),
   (0,145199363825,139095848200,0,4082),
   (0,139311488825,139311473200,0,5444),
   (0,144947816950,144947801325,0,792),
   (0,132465801325,132465785700,0,20),
   (0,145435707575,139332191950,0,4062),
   (0,151294316950,145190801325,0,2036),
   (0,144946676325,138843160700,0,4073),
   (0,152056457575,145952941950,0,4044),
   (0,151804145075,145700629450,0,295),
   (0,145189598826,145189598825,0,3),
   (0,131977880075,131977489450,0,2),
   (0,145454833225,145454833200,0,81),
   (0,120268130075,114164614450,0,1118),
   (0,120513442575,120269301950,0,27),
   (0,145649786325,145649395700,0,1522),
   (0,145191583200,145181817575,0,2334),
   (0,132486520700,126383005075,0,8131),
   (0,152272098825,152272083200,0,1),
   (0,152321739450,152311973825,0,1509),
   (0,144692349450,138588833825,0,4071),
   (0,139342740075,139098599450,0,1093),
   (0,144947052575,144937286950,0,12),
   (0,132984177575,132974411950,0,3126),
   (0,145445911950,139342396325,0,1968),
   (0,107553693826,107553693825,0,686),
   (0,139575959450,139566193825,0,1436),
   (0,151811912575,145708396950,0,380),
   (0,145952943825,145943178200,0,357),
   (0,145455709451,145455709450,0,9),
   (0,138834178825,138590038200,0,735),
   (0,145964272575,145954506950,0,8107),
   (0,132984195100,132984195075,0,179),
   (0,145710382575,139606866950,0,978),
   (0,139098289450,139088523825,0,162),
   (0,145944790700,145700650075,0,2583),
   (0,143918846975,143674706350,0,694),
   (0,107288393850,107288378225,0,17),
   (0,145618846975,139515331350,0,572),
   (0,120502050100,120257909475,0,655),
   (0,138813378225,132709862600,0,748),
   (0,139342300100,139342284475,0,758),
   (0,138567691350,138567690725,0,46),
   (0,120257534476,120257534475,0,588),
   (0,126889175100,126888784475,0,105),
   (0,139584878225,139575112600,0,169),
   (0,139596988225,139596987600,0,4),
   (0,132445440725,132435675100,0,310),
   (0,144682159475,138578643850,0,4096),
   (0,132730206350,132486065725,0,109),
   (0,144672018850,138568503225,0,1728),
   (0,144907175100,138803659475,0,3559),
   (0,145670065725,139566550100,0,1359),
   (0,145395471976,145395471975,0,17),
   (0,151041175100,144937659475,0,2041),
   (0,144936909475,144936893850,0,1270),
   (0,145425190725,145181050100,0,9159),
   (0,126636925100,126627159475,0,505),
   (0,145965081975,145965081350,0,1360),
   (0,113655581976,113655581975,0,26),
   (0,138314566350,138314175725,0,144),
   (0,145414175725,145404410100,0,4350),
   (0,138325113250,138325113225,0,7),
   (0,145191535100,145191519475,0,170),
   (0,150530988225,144427472600,0,11),
   (0,139076691350,139076300725,0,1430),
   (0,138579425725,138579035100,0,3278),
   (0,139088410100,132984894475,0,1002),
   (0,132992331975,126888816350,0,194),
   (0,139067722600,139067331975,0,2097),
   (0,139088425725,138844285100,0,2549),
   (0,120015003850,120014613225,0,34),
   (0,126382972600,120279456975,0,2052),
   (0,132974003850,132964238225,0,6104),
   (0,107817769476,107817769475,0,26),
   (0,139322081975,139312316350,0,401),
   (0,152068191350,145964675725,0,6087),
   (0,145892316975,145882551350,0,4037),
   (0,126889191975,126888801350,0,23),
   (0,145668879475,139565363850,0,255),
   (0,145690363851,145690363850,0,1),
   (0,125854051351,125854051350,0,13),
   (0,144946254475,144946238850,0,273),
   (0,145436082600,139332566975,0,4072),
   (0,138081020100,131977504475,0,6108),
   (0,120523598850,120523598225,0,2083),
   (0,145903691975,145893926350,0,4582),
   (0,132954488850,126850973225,0,2295),
   (0,139322082625,139322082600,0,13),
   (0,152027973225,145924457600,0,4085),
   (0,126879051975,126634911350,0,1999),
   (0,139311864475,139311473850,0,9),
   (0,145953661350,145709520725,0,4401),
   (0,138588833225,138579067600,0,4393),
   (0,133238833225,132994692600,0,3254),
   (0,145708380100,139604864475,0,4070),
   (0,151792380100,145688864475,0,2032),
   (0,139332239475,139088098850,0,8696),
   (0,139352989475,133249473850,0,3431),
   (0,126616177601,126616177600,0,36),
   (0,145699380725,139595865100,0,1126),
   (0,132739630725,126636115100,0,780),
   (0,145923240100,145913474475,0,3),
   (0,145445130726,145445130725,0,18),
   (0,152301802600,152057661975,0,2021),
   (0,151548225100,145444709475,0,1088),
   (0,152310350100,152309959475,0,47),
   (0,151304896975,145201381350,0,2026),
   (0,152068615725,145965100100,0,5818),
   (0,145710350725,139606835100,0,3131),
   (0,145709991350,139606475725,0,2751),
   (0,139596304475,139352163850,0,259),
   (0,120523664475,120279523850,0,10040),
   (0,152058055725,145954540100,0,1221),
   (0,145120425751,145120425750,0,458),
   (0,144398550750,144398160125,0,28),
   (0,151488785125,151488394500,0,83),
   (0,145395425750,139291910125,0,51),
   (0,139331753875,133228238250,0,115),
   (0,143919660125,143675519500,0,18),
   (0,145629425750,145629035125,0,2143),
   (0,107797785750,107797785125,0,243),
   (0,139087629500,139087628875,0,316),
   (0,145638816375,145629050750,0,31),
   (0,139076707000,132973191375,0,1534),
   (0,132476317000,132476316375,0,52),
   (0,133197816375,132953675750,0,115),
   (0,139595082000,139350941375,0,4082),
   (0,138335332000,138334941375,0,71),
   (0,152046660126,152046660125,0,1),
   (0,139088082000,139087691375,0,1877),
   (0,126637316376,126637316375,0,2),
   (0,145202207000,139098691375,0,181),
   (0,139047004500,139046613875,0,49),
   (0,151273567000,145170051375,0,539),
   (0,126127879500,126127863875,0,577),
   (0,152047004500,145943488875,0,3825),
   (0,126635301375,126634910750,0,1603),
   (0,132231395125,126127879500,0,786),
   (0,145445848250,145201707625,0,158),
   (0,151040004500,144936488875,0,1220),
   (0,152311488875,152067348250,0,635),
   (0,138589629500,132486113875,0,3771),
   (0,145923629500,145913863875,0,1176),
   (0,152320535750,152320520125,0,7),
   (0,152301817000,152057676375,0,654),
   (0,151048973900,151048973875,0,285),
   (0,113901317650,113901317625,0,575),
   (0,139087661375,139087645750,0,21),
   (0,144916568250,144916567625,0,3802),
   (0,151050161375,144946645750,0,1015),
   (0,151020489500,151010723875,0,4),
   (0,139566193250,139566192625,0,6),
   (0,132486130125,126382614500,0,285),
   (0,126891223875,126890833250,0,1),
   (0,152322896375,152322895750,0,63),
   (0,132231412000,126127896375,0,1551),
   (0,132994708875,132994693250,0,22),
   (0,132720490125,132476349500,0,1401),
   (0,138824037000,138824021375,0,176),
   (0,139088490125,138844349500,0,27),
   (0,152058083875,151813943250,0,443),
   (0,151811897000,145708381375,0,406),
   (0,132485740750,126382225125,0,417),
   (0,151773256375,145669740750,0,194),
   (0,152058428250,145954912625,0,1941),
   (0,152261522625,152017382000,0,2029),
   (0,145963882000,145963491375,0,1673),
   (0,132964663876,132964663875,0,11),
   (0,139606085751,139606085750,0,236),
   (0,132740867650,132740867625,0,4350),
   (0,151813931375,151813540750,0,248),
   (0,132484504525,132484113900,0,2993),
   (0,143930207650,137826692025,0,376),
   (0,132485676400,126382160775,0,2029),
   (0,150756004525,144652488900,0,221),
   (0,151303270150,145199754525,0,2033),
   (0,139097410775,132993895150,0,1860),
   (0,145932192025,145688051400,0,4380),
   (0,132984145150,126880629525,0,5584),
   (0,132466192025,132222051400,0,3763),
   (0,131977926401,131977926400,0,1),
   (0,145181457650,145171692025,0,132),
   (0,139586567025,139342426400,0,113),
   (0,151048973900,144945458275,0,14),
   (0,139565380150,139321239525,0,2031),
   (0,151813427025,145709911400,0,2030),
   (0,126382192650,126381802025,0,1300),
   (0,151549380150,145445864525,0,2026),
   (0,138824005150,138579864525,0,144),
   (0,144693161400,138589645775,0,4060),
   (0,132740833275,126637317650,0,108),
   (0,151814333275,151813942650,0,6),
   (0,151303677650,145200162025,0,2034),
   (0,139352505775,133248990150,0,1111),
   (0,138833771400,132730255775,0,780),
   (0,133218552650,132974412025,0,2025),
   (0,145934193275,145690052650,0,3244),
   (0,131723615776,131723615775,0,37),
   (0,132974787650,132730647025,0,2029),
   (0,152261912650,152017772025,0,2021),
   (0,152068178275,145964662650,0,4017),
   (0,132485741400,126382225775,0,296),
   (0,152310366400,152066225775,0,1594),
   (0,151794007025,145690491400,0,2023),
   (0,145192023300,145192023275,0,7515),
   (0,145700617650,139597102025,0,4044),
   (0,152311978275,152311587650,0,1069),
   (0,139593895801,139593895800,0,1348),
   (0,126870067675,126625927050,0,3032),
   (0,145943895801,145943895800,0,7),
   (0,120014614550,113911098925,0,158),
   (0,145963442675,145963052050,0,5),
   (0,145425177050,145415411425,0,522),
   (0,107817771425,107817770800,0,121),
   (0,120533020801,120533020800,0,31),
   (0,145953755175,145709614550,0,1695),
   (0,133227115200,133227115175,0,11),
   (0,144947037050,144937271425,0,116),
   (0,139594708925,139350568300,0,1543),
   (0,145944709550,145944708925,0,1423),
   (0,152322850175,152322849550,0,111),
   (0,152047880800,145944365175,0,4035),
   (0,152260725175,152016584550,0,155),
   (0,139341975175,133238459550,0,825),
   (0,126881068925,126881053300,0,15),
   (0,145709975175,139606459550,0,4718),
   (0,132710350800,126606835175,0,4377),
   (0,145191225800,139087710175,0,1375),
   (0,145710007050,145700241425,0,81),
   (0,150797101450,150797101425,0,77),
   (0,139351789550,133248273925,0,3),
   (0,151559633925,151549868300,0,504),
   (0,151049380825,144945865200,0,231),
   (0,151558365200,145454849575,0,574),
   (0,133218146450,132974005825,0,27),
   (0,139321677700,133218162075,0,6078),
   (0,151285365200,145181849575,0,948),
   (0,139352600200,139352599575,0,12380),
   (0,138824006450,132720490825,0,592),
   (0,139312303325,133208787700,0,1415),
   (0,139605678325,139595912700,0,3090),
   (0,139597132075,139597131450,0,12396),
   (0,145456444575,139352928950,0,2471),
   (0,151793975825,145690460200,0,2016),
   (0,152272085825,152027945200,0,530),
   (0,145954570200,145944804575,0,1098),
   (0,152047508950,152037743325,0,189),
   (0,138823225225,132719709600,0,442),
   (0,126891193976,126891193975,0,10),
   (0,139342381475,133238865850,0,4965),
   (0,145709209600,139605693975,0,5207),
   (0,152270897726,152270897725,0,2),
   (0,138590053975,132486538350,0,11),
   (0,152067428976,152067428975,0,8),
   (0,150797101500,150797101475,0,234),
   (0,139088508350,132984992725,0,4506),
   (0,145710415225,139606899600,0,2652),
   (0,145962710250,145962694625,0,1870),
   (0,126636944625,126627179000,0,1580),
   (0,145708804625,139605289000,0,2716),
   (0,145954929625,145710789000,0,6368),
   (0,152302634000,152302633375,0,116),
   (0,133228335900,132984195275,0,6),
   (0,152322117150,152322101525,0,385),
   (0,151783836525,145680320900,0,269),
   (0,152312369025,152068228400,0,172),
   (0,152067852800,152067852175,0,163),
   (0,145709618450,139606102825,0,972),
   (0,152322572850,152322572225,0,466),
   (0,94328580051,94328189426,0,257),
   (0,107492658176,107492642551,0,338),
   (0,132941861301,126838345676,0,91),
   (0,145129751926,144885611301,0,468),
   (0,145374283176,139270767551,0,770),
   (0,126361017551,126361001926,0,58),
   (0,138071158176,138070767551,0,42),
   (0,151811798801,151811783176,0,1178),
   (0,132893048801,126789533176,0,91),
   (0,133234846301,133234845676,0,329),
   (0,119495002551,119495001926,0,43),
   (0,125589143176,125589142551,0,78),
   (0,152210627551,152210626926,0,58),
   (0,114164142551,113920001926,0,449),
   (0,132231330676,132231330051,0,2120),
   (0,145436017551,145191876926,0,237),
   (0,139309470676,139299705051,0,123),
   (0,126331361301,126331345676,0,5),
   (0,139027064426,139027048801,0,769),
   (0,139047361301,139046970676,0,1),
   (0,101460251926,101459861301,0,117),
   (0,145689548801,139586033176,0,4042),
   (0,145667298801,139563783176,0,46),
   (0,126849330051,126605189426,0,1196),
   (0,94848158176,88744642551,0,75),
   (0,144673158176,144429017551,0,226),
   (0,120228251926,120218486301,0,128),
   (0,120238798801,120238408176,0,42),
   (0,145180595676,145180205051,0,1353),
   (0,139088017551,139087626926,0,6106),
   (0,145423970676,139320455051,0,2984),
   (0,132466158176,132465767551,0,132),
   (0,145201705051,145191939426,0,7),
   (0,114175158176,114174767551,0,633),
   (0,152047814426,145944298801,0,4075),
   (0,133228299426,133228298801,0,60),
   (0,139595501926,139351361301,0,98),
   (0,145456455676,145456455051,0,6),
   (0,94553205701,94553205676,0,209),
   (0,131721174426,131711408801,0,45),
   (0,125090705701,125090705676,0,143),
   (0,139329002551,139328986926,0,11),
   (0,152259455676,152259065051,0,103),
   (0,145696971301,145696955676,0,124),
   (0,132700080676,132699690051,0,49),
   (0,144946565051,144936799426,0,778),
   (0,126057518801,126057518176,0,151),
   (0,126604393201,126604393176,0,45),
   (0,132425096926,132425096301,0,8),
   (0,145609080676,139505565051,0,1411),
   (0,138060643176,138050877551,0,83),
   (0,150287596301,144184080676,0,28),
   (0,133208690051,133208299426,0,18485),
   (0,131682925051,131682924426,0,1071),
   (0,126566127551,120462611926,0,24),
   (0,150257924426,144154408801,0,72),
   (0,150775893176,144672377551,0,237),
   (0,151811830676,145708315051,0,2043),
   (0,138548955676,138548565051,0,102),
   (0,138334111926,138324346301,0,178),
   (0,126118111926,126118096301,0,3288),
   (0,139098174426,139088408801,0,4501),
   (0,125854049451,125854049426,0,31),
   (0,133237268176,133237252551,0,2394),
   (0,152311861926,152067721301,0,4065),
   (0,139341174426,139340783801,0,8989),
   (0,152058361926,145954846301,0,4075),
   (0,151548611926,145445096301,0,2043),
   (0,132730658801,126627143176,0,2009),
   (0,120523658801,120279518176,0,12604),
   (0,132659081301,132649315676,0,109),
   (0,152054003176,152053612551,0,1762),
   (0,133245800051,133245409426,0,1443),
   (0,113158690676,113158300051,0,133),
   (0,144936034426,138832518801,0,89),
   (0,145191112551,144946971926,0,2),
   (0,125598941301,125598940676,0,68),
   (0,143655971926,143411831301,0,1526),
   (0,114173565676,114173550051,0,31),
   (0,145629409426,145385268801,0,4095),
   (0,150532534426,144429018801,0,70),
   (0,137806378176,137796612551,0,39),
   (0,125853643801,125609503176,0,104),
   (0,126879425051,126869659426,0,1),
   (0,133218878176,133218487551,0,2625),
   (0,132963425051,132963034426,0,206),
   (0,145649362551,139545846926,0,4092),
   (0,152272018801,152027878176,0,2037),
   (0,145415003176,145170862551,0,18),
   (0,145445863176,145445862551,0,1),
   (0,144683378176,138579862551,0,4028),
   (0,151519331301,145415815676,0,2036),
   (0,151783800051,145680284426,0,2034),
   (0,139607315676,139607300051,0,30519),
   (0,152308316301,152307925676,0,1466),
   (0,94838003801,88734488176,0,240),
   (0,150775894426,144672378801,0,69),
   (0,145708316301,139604800676,0,5103),
   (0,88743878826,88743878801,0,44),
   (0,138314581926,138304816301,0,1062),
   (0,133217316301,133207550676,0,7642),
   (0,132974347551,132730206926,0,7807),
   (0,145404831926,145404441301,0,2297),
   (0,120024363176,120014597551,0,4089),
   (0,126881003826,126881003801,0,83),
   (0,139536097551,139291956926,0,6494),
   (0,139078285051,138834144426,0,6090),
   (0,120522831951,120522831926,0,73),
   (0,120522847551,120278706926,0,1457),
   (0,151558410051,145454894426,0,2036),
   (0,145710394451,145710394426,0,5),
   (0,138841926301,138841535676,0,29),
   (0,152221223176,151977082551,0,1778),
   (0,132729816951,132729816926,0,1),
   (0,151244285676,145140770051,0,2044),
   (0,138842333176,138842332551,0,8425),
   (0,132486473176,132486082551,0,14),
   (0,144691957551,138588441926,0,4088),
   (0,145171660676,145171645051,0,18760),
   (0,145952129426,145707988801,0,4347),
   (0,120503316926,120259176301,0,2043),
   (0,120533020051,120523254426,0,2042),
   (0,145943988801,145699848176,0,6099),
   (0,151771630051,145668114426,0,2031),
   (0,138832958176,138588817551,0,912),
   (0,152038036301,145934520676,0,4077),
   (0,151762661301,145659145676,0,2032),
   (0,151549380051,145445864426,0,2035),
   (0,120269317576,120269317551,0,2),
   (0,126383005051,126382614426,0,16455),
   (0,152057239426,145953723801,0,4055),
   (0,114135318176,113891177551,0,5965),
   (0,107817740076,107817740051,0,1738),
   (0,132963849426,132954083801,0,2120),
   (0,145953303176,145953302551,0,2381),
   (0,152291208801,152047068176,0,2033),
   (0,133238505676,132994365051,0,91),
   (0,145424787551,145415021926,0,13),
   (0,152057209426,145953693801,0,4063),
   (0,139342771951,139342771926,0,1),
   (0,145963506301,145953740676,0,8100),
   (0,145669725676,139566210051,0,9),
   (0,145953725676,145709585051,0,5848),
   (0,152322960051,152322569426,0,4053),
   (0,152058038801,145954523176,0,4047),
   (0,151559617551,145456101926,0,2026),
   (0,145965119426,145964728801,0,20),
   (0,101437971326,101193830701,0,27),
   (0,100686424451,100686408826,0,182),
   (0,88480158826,88479768201,0,38),
   (0,137816096326,137806330701,0,1306),
   (0,132220799451,132220783826,0,9),
   (0,139321174451,139311408826,0,106),
   (0,152321971326,152321955701,0,61),
   (0,133186425076,133186424451,0,19),
   (0,107776658826,107532518201,0,144),
   (0,150501659451,150501658826,0,17),
   (0,144671971326,144662205701,0,6),
   (0,144184471326,144174705701,0,2118),
   (0,132486424451,126382908826,0,446),
   (0,133196596326,133186830701,0,3102),
   (0,114144253201,114144252576,0,11),
   (0,120531377576,120531361951,0,37),
   (0,126880190076,126879799451,0,1182),
   (0,145710658826,139607143201,0,6881),
   (0,94848174451,94847783826,0,38),
   (0,133217315076,133207549451,0,32),
   (0,139077861951,132974346326,0,3933),
   (0,132230611951,126127096326,0,3675),
   (0,138569299451,138569283826,0,4100),
   (0,144947799451,138844283826,0,874),
   (0,126626330701,126625940076,0,12472),
   (0,152321252576,152311486951,0,2038),
   (0,133247830701,133238065076,0,4124),
   (0,132974799451,132730658826,0,325),
   (0,145679908826,145670143201,0,1898),
   (0,152180565726,152180565701,0,2564),
   (0,120276268826,114172753201,0,176),
   (0,138069643826,138069628201,0,152),
   (0,132455175076,132454784451,0,466),
   (0,151029393826,144925878201,0,487),
   (0,132231737576,132231346951,0,1591),
   (0,139596190701,139586425076,0,25),
   (0,144671206326,144661440701,0,13),
   (0,101439190701,101439175076,0,15),
   (0,125863409451,125863393826,0,9),
   (0,151537612576,145434096951,0,2047),
   (0,126636440701,120532925076,0,1),
   (0,126116925076,125872784451,0,1061),
   (0,145180206326,145179815701,0,3984),
   (0,133227471951,133217706326,0,2),
   (0,133248956326,133239190701,0,3777),
   (0,101205628201,101205612576,0,1198),
   (0,144692721951,144682956326,0,19),
   (0,101459534451,101449768826,0,750),
   (0,132720081326,126616565701,0,112),
   (0,138813456326,132709940701,0,89),
   (0,132994315701,132984550076,0,3904),
   (0,152291206326,152047065701,0,2031),
   (0,152301003201,152056862576,0,2033),
   (0,150735660076,144632144451,0,161),
   (0,144154035076,144154019451,0,6767),
   (0,113900503826,107796988201,0,36),
   (0,132709878826,132700113201,0,8144),
   (0,151050894451,144947378826,0,2040),
   (0,114154425701,114154035076,0,3070),
   (0,145423972576,145423956951,0,378),
   (0,144926691326,144682550701,0,2402),
   (0,132994660076,132984894451,0,12940),
   (0,132201706951,126098191326,0,416),
   (0,126606785076,126362644451,0,3165),
   (0,126107972576,126098206951,0,5116),
   (0,132954456951,126850941326,0,2052),
   (0,107817363201,107807597576,0,2372),
   (0,120533769451,120533378826,0,2153),
   (0,139586128826,139341988201,0,2026),
   (0,152310769451,152066628826,0,4064),
   (0,113646613826,113646223201,0,113),
   (0,132963020076,126859504451,0,2105),
   (0,132719660701,126616145076,0,1853),
   (0,133249348201,133248957576,0,1512),
   (0,151732957576,145629441951,0,2043),
   (0,132954441951,126850926326,0,2262),
   (0,133178285701,132934145076,0,26),
   (0,132954457576,132710316951,0,4868),
   (0,126606426326,120502910701,0,1352),
   (0,144947832576,138844316951,0,3704),
   (0,152057223201,145953707576,0,4044),
   (0,151803738826,145700223201,0,2016),
   (0,126615380076,126371239451,0,1595),
   (0,114174755076,114164989451,0,7261),
   (0,151559520701,145456005076,0,2029),
   (0,132963833226,132963833201,0,288),
   (0,151051333201,144947817576,0,2033),
   (0,150542755076,144439239451,0,2039),
   (0,132730286326,132730270701,0,16276),
   (0,139596301951,139352161326,0,4072),
   (0,139037661951,138793521326,0,907),
   (0,138823990076,138823599451,0,5841),
   (0,150541974451,144438458826,0,2039),
   (0,151783771326,145680255701,0,2023),
   (0,152301365076,152057224451,0,2021),
   (0,145709990076,145700224451,0,18126),
   (0,144438850076,138335334451,0,4075),
   (0,144936913201,144936912576,0,1778),
   (0,151773646951,145670131326,0,2023),
   (0,152322131326,152312365701,0,2021),
   (0,132720522576,126617006951,0,5041),
   (0,139342819451,139342428826,0,65504),
   (0,132740460701,126636945076,0,5342),
   (0,133249445701,133249055076,0,2048),
   (0,151813931326,145710415701,0,2021),
   (0,138547753226,138303612601,0,433),
   (0,133177050101,133167284476,0,3085),
   (0,120491893851,120482128226,0,849),
   (0,151029393851,144925878226,0,2048),
   (0,139321190726,139077050101,0,3054),
   (0,152312206351,152068065726,0,1913),
   (0,145911440726,145901675101,0,5696),
   (0,145169644476,145169643851,0,8),
   (0,113891128226,107787612601,0,153),
   (0,138325503226,132221987601,0,2047),
   (0,119984112601,119974346976,0,63),
   (0,120482550101,120238409476,0,2572),
   (0,139330612601,139330596976,0,400),
   (0,133247784476,133238018851,0,2064),
   (0,152015768851,145912253226,0,4082),
   (0,145678659476,145668893851,0,4009),
   (0,151813815726,145710300101,0,2032),
   (0,152045862601,145942346976,0,4075),
   (0,120004862601,113901346976,0,1912),
   (0,139088065726,139078300101,0,484),
   (0,133248253226,133248237601,0,1544),
   (0,138844362601,132740846976,0,5849),
   (0,125833706976,125833316351,0,196),
   (0,149525113226,143421597601,0,1606),
   (0,138060660101,131957144476,0,2046),
   (0,145424331976,139320816351,0,4041),
   (0,151773160101,145669644476,0,2040),
   (0,145882550726,145872785101,0,6136),
   (0,150531378851,144427863226,0,2044),
   (0,132465753851,132455988226,0,2131),
   (0,139097394476,132993878851,0,290),
   (0,126381003851,126371238226,0,13664),
   (0,139302097601,139301706976,0,1991),
   (0,151051316351,144947800726,0,2032),
   (0,151752894476,145649378851,0,2041),
   (0,145934144476,145690003851,0,6083),
   (0,151031035101,144927519476,0,2034),
   (0,151284956976,145181441351,0,2030),
   (0,145202160101,139098644476,0,2524),
   (0,144388410726,138284895101,0,4078),
   (0,138793098226,138548957601,0,3),
   (0,145678270101,145678254476,0,2),
   (0,145200910726,139097395101,0,3876),
   (0,145170457601,145170066976,0,3946),
   (0,144926707601,144916941976,0,10094),
   (0,126637254476,120533738851,0,4078),
   (0,120268520101,114165004476,0,2036),
   (0,139586488851,139342348226,0,2021),
   (0,132974395101,126870879476,0,2085),
   (0,145943160726,145699020101,0,6045),
   (0,138590067601,138590066976,0,4268),
   (0,132455223851,132445458226,0,447),
   (0,145453661351,145443895726,0,3732),
   (0,120533348851,120523583226,0,562),
   (0,133188442601,132944301976,0,1871),
   (0,139097426976,139087661351,0,2566),
   (0,126616583851,126616583226,0,711),
   (0,126860740101,126860739476,0,12398),
   (0,152066223851,145962708226,0,6065),
   (0,145710020726,145700255101,0,18072),
   (0,152250943226,152006802601,0,2029),
   (0,152321646351,152311880726,0,2030),
   (0,139087678226,139087677601,0,4480),
   (0,151792771351,145689255726,0,2011),
   (0,132486552601,126383036976,0,8114),
   (0,145659162601,145415021976,0,7812),
   (0,145700568851,145456428226,0,1086),
   (0,126128725101,120025209476,0,2029),
   (0,139352193851,133248678226,0,5),
   (0,152066600726,145963085101,0,6037),
   (0,133248663226,133238897601,0,2027),
   (0,139352163851,139342398226,0,5992),
   (0,132984992601,132984601976,0,84368),
   (0,145944790101,145700649476,0,5993),
   (0,143919253876,143675113251,0,1280),
   (0,132689175751,126585660126,0,2338),
   (0,138578238251,132474722626,0,1238),
   (0,150795816376,144692300751,0,2031),
   (0,139597003876,139596988251,0,3045),
   (0,139583722626,139339582001,0,2266),
   (0,132455597626,126352082001,0,3167),
   (0,145171222626,139067707001,0,4071),
   (0,143676316376,143675925751,0,3853),
   (0,126870066376,126869675751,0,1424),
   (0,145679441376,145669675751,0,4704),
   (0,152318910126,152309144501,0,824),
   (0,144937660126,138834144501,0,1457),
   (0,126890019501,126880253876,0,1934),
   (0,126382613251,126372847626,0,1448),
   (0,132994738251,132984972626,0,3037),
   (0,137308332626,137064192001,0,11592),
   (0,137572395126,137562629501,0,8468),
   (0,144682160751,144672395126,0,2),
   (0,145942707626,145932942001,0,1728),
   (0,132211082626,126107567001,0,4226),
   (0,145658738901,145658738876,0,18627),
   (0,151782567001,145679051376,0,2025),
   (0,151264223251,145160707626,0,2034),
   (0,151782582626,145679067001,0,2023),
   (0,151791973251,145688457626,0,2025),
   (0,131977926376,125874410751,0,333),
   (0,133218567001,132974426376,0,2024),
   (0,152301801376,152057660751,0,2010),
   (0,107299364501,101195848876,0,778),
   (0,126606786376,126362645751,0,1729),
   (0,144174770751,144174380126,0,2451),
   (0,139546255126,139302114501,0,9768),
   (0,151987286376,145883770751,0,4065),
   (0,139332223876,139332208251,0,6),
   (0,139098239501,139088473876,0,3970),
   (0,139352177001,133248661376,0,31),
   (0,145434146376,145190005751,0,1285),
   (0,151548599501,145445083876,0,2017),
   (0,145415802626,145415412001,0,5292),
   (0,145181052626,139077537001,0,213),
   (0,132984599501,132984583876,0,55743),
   (0,145710818251,145710427626,0,61873),
   (0,152300568876,152056428251,0,2015),
   (0,132740818876,132740428251,0,3521),
   (0,151783428251,145679912626,0,2000),
   (0,126372866376,126372850751,0,541),
   (0,145445913876,145445913251,0,78469),
   (0,138834195126,138833804501,0,31870),
   (0,152057663876,145954148251,0,3982),
   (0,152312773876,152068633251,0,6010),
   (0,119739973276,119495832651,0,274),
   (0,151986457651,145882942026,0,4081),
   (0,114155207651,113911067026,0,24),
   (0,139342332651,139342317026,0,60),
   (0,131723582651,131723192026,0,4032),
   (0,145405613901,145161473276,0,620),
   (0,101450160776,101449770151,0,1683),
   (0,126860707651,126616567026,0,1996),
   (0,139077129526,139067363901,0,1072),
   (0,152038067026,145934551401,0,4037),
   (0,132730285776,132720520151,0,4826),
   (0,132995160776,126891645151,0,4409),
   (0,151800927026,145697411401,0,2028),
   (0,145913036401,145668895776,0,6074),
   (0,113402896401,113402895776,0,1960),
   (0,139565395776,139321255151,0,2010),
   (0,145953677026,145709536401,0,14080),
   (0,139322442651,139322052026,0,4387),
   (0,152310348901,152066208276,0,4019),
   (0,151295145776,145191630151,0,2010),
   (0,126127505776,120023990151,0,4453),
   (0,145659927651,145415787026,0,1828),
   (0,139302130776,133198615151,0,5687),
   (0,138325583926,138325583901,0,2035),
   (0,126890443276,126880677651,0,2028),
   (0,152312740151,152068599526,0,6017),
   (0,132740022026,132730256401,0,2864),
   (0,145679490801,145679490776,0,25363),
   (0,145944740776,145700600151,0,5998),
   (0,145669335151,145425194526,0,122),
   (0,145924038276,145679897651,0,5967),
   (0,152322928901,152322538276,0,2008),
   (0,145924460776,145680320151,0,6026),
   (0,152057680151,145954164526,0,3996),
   (0,132923973926,126820458301,0,218),
   (0,152006395801,145902880176,0,4059),
   (0,151294677051,145191161426,0,2028),
   (0,152309145801,152065005176,0,2262),
   (0,145689224551,145689223926,0,52628),
   (0,144946661426,144936895801,0,3128),
   (0,152280661426,152036520801,0,2020),
   (0,126881458301,126637317676,0,3920),
   (0,143920474551,143676333926,0,5924),
   (0,145688458926,145688443301,0,7926),
   (0,120249005801,114145490176,0,3648),
   (0,145200958926,139097443301,0,1158),
   (0,138590037051,132486521426,0,1239),
   (0,132994365176,132984599551,0,6053),
   (0,133217756426,132973615801,0,2024),
   (0,119770897676,119770897051,0,1232),
   (0,144693178301,144683412676,0,9433),
   (0,151813131426,145709615801,0,2004),
   (0,126637303926,120533788301,0,8165),
   (0,145446319551,145445928926,0,14971),
   (0,145943960801,145699820176,0,6000),
   (0,145201398926,139097883301,0,343),
   (0,152068227676,145964712051,0,5969),
   (0,120493130826,120248990201,0,2504),
   (0,151304849576,145201333951,0,2020),
   (0,145679084576,145679083951,0,74513),
   (0,138589646451,132486130826,0,1702),
   (0,152320912076,152311146451,0,2013),
   (0,144428693951,138325178326,0,4053),
   (0,139351740826,133248225201,0,5),
   (0,152047068951,145943553326,0,3980),
   (0,126891631451,126891240826,0,2031),
   (0,145425600826,145425585201,0,36968),
   (0,152311538326,152067397701,0,4002),
   (0,145699429576,145699038951,0,6937),
   (0,151803773326,145700257701,0,1995),
   (0,145709618326,145699852701,0,16090),
   (0,145434553351,145190412726,0,2770),
   (0,138569725851,138569725226,0,2021),
   (0,132993959601,132984193976,0,6082),
   (0,152322115851,152312350226,0,2011),
   (0,145709569601,139606053976,0,1238),
   (0,152320928976,152311163351,0,2003),
   (0,145456460851,145456070226,0,24387),
   (0,152310773976,152066633351,0,4032),
   (0,145965118351,145964727726,0,10003),
   (0,152037304001,145933788376,0,4020),
   (0,145924444626,145680304001,0,6028),
   (0,132994742126,132984976501,0,14103),
   (0,133218977126,132974836501,0,2136),
   (0,152292055876,152047915251,0,1996),
   (0,139606851526,139597085901,0,12583),
   (0,139098274026,139088508401,0,4609),
   (0,145710837151,139607321526,0,9002),
   (0,145710414676,145700649051,0,42635),
   (0,145690493451,145690477826,0,282182),
   (0,152302229126,152058088501,0,1938),
   (0,151721174452,151711408827,0,205),
   (0,119475471327,119231330702,0,666),
   (0,139563377577,139563361952,0,67),
   (0,139075471327,132971955702,0,2030),
   (0,113412190077,113402424452,0,2958),
   (0,120493065077,120493049452,0,530),
   (0,133248533827,133248518202,0,904),
   (0,114123925077,114123924452,0,283),
   (0,88479799452,88479783827,0,2196),
   (0,144886424452,144876658827,0,656),
   (0,144173924452,143929783827,0,475),
   (0,144907127577,144662986952,0,41),
   (0,145962596952,145962596327,0,1824),
   (0,144407533827,144163393202,0,160),
   (0,132464955702,132464565077,0,7873),
   (0,143930190077,143920424452,0,445),
   (0,132710268202,132466127577,0,6),
   (0,150257549452,150247783827,0,1818),
   (0,113900518202,107797002577,0,14780),
   (0,132465752577,126362236952,0,78),
   (0,151549346327,151305205702,0,727),
   (0,119506393202,113402877577,0,29),
   (0,151772408827,145668893202,0,2070),
   (0,145934143202,145934127577,0,662),
   (0,145180643202,145180627577,0,22),
   (0,137827128202,137827127577,0,903),
   (0,144947440077,144947049452,0,272),
   (0,132984174452,126880658827,0,393),
   (0,126891612577,126891611952,0,1252),
   (0,124602440702,124592675077,0,10668),
   (0,151243065727,151243065702,0,28),
   (0,151468456327,151468065702,0,163),
   (0,119739940702,119495800077,0,3007),
   (0,131722753202,125619237577,0,914),
   (0,107309471977,107309471952,0,20),
   (0,145191112577,144946971952,0,412),
   (0,126321987577,126321596952,0,2068),
   (0,113636831327,113636440702,0,1045),
   (0,150765737577,144662221952,0,2019),
   (0,150288003202,144184487577,0,1739),
   (0,144947784452,144947768827,0,159),
   (0,145433331327,139329815702,0,4190),
   (0,113910675077,113666534452,0,5219),
   (0,145952471952,145708331327,0,2663),
   (0,151977096952,151976706327,0,1339),
   (0,145922409452,145678268827,0,6230),
   (0,145435300077,145191159452,0,4158),
   (0,145199768827,145190003202,0,4153),
   (0,139575940702,139331800077,0,24),
   (0,119770878227,119770878202,0,693),
   (0,145710331327,139606815702,0,2020),
   (0,126128721977,126128721952,0,1702),
   (0,139586956327,139586940702,0,4694),
   (0,150257144452,150013003827,0,1107),
   (0,132435285077,132435269452,0,25007),
   (0,126361441327,126117300702,0,1536),
   (0,138325113202,138080972577,0,72),
   (0,114175894477,114175894452,0,940),
   (0,145638410077,145394269452,0,4117),
   (0,151293097577,145189581952,0,2057),
   (0,145434504452,145434503827,0,28),
   (0,145456379452,145456378827,0,281),
   (0,120238816327,114135300702,0,67),
   (0,139594675702,139584910077,0,11),
   (0,152057566327,145954050702,0,4139),
   (0,132993128827,126889613202,0,360),
   (0,132221660077,132211894452,0,129),
   (0,126636894452,126636503827,0,290),
   (0,152281050702,152036910077,0,1239),
   (0,139597082577,139597081952,0,5201),
   (0,149769270077,149759504452,0,841),
   (0,151732551327,145629035702,0,2086),
   (0,144184504452,144174738827,0,24),
   (0,139332160702,133228645077,0,2359),
   (0,88744691952,88744676327,0,4221),
   (0,107807957577,107563816952,0,212),
   (0,126098207602,126098207577,0,23),
   (0,139057973202,132954457577,0,1493),
   (0,120258770077,114155254452,0,171),
   (0,145933770077,145689629452,0,6188),
   (0,151783785702,145680270077,0,2059),
   (0,132994754452,126891238827,0,18241),
   (0,145394676977,145394676952,0,34),
   (0,145443911327,145443895702,0,4863),
   (0,126870848827,126861083202,0,223),
   (0,120268130702,120268130077,0,439),
   (0,139350942577,133247426952,0,3012),
   (0,145424786327,145415020702,0,477),
   (0,152027911327,145924395702,0,3525),
   (0,151803317577,145699801952,0,1842),
   (0,145709598827,139606083202,0,4130),
   (0,132973208827,126869693202,0,53),
   (0,144693521327,144693130702,0,2271),
   (0,138325568227,138325568202,0,4),
   (0,151020896327,144917380702,0,2067),
   (0,145445130702,139341615077,0,2535),
   (0,139596740077,139352599452,0,17647),
   (0,114175584452,114175568827,0,395),
   (0,126636912577,126636521952,0,5709),
   (0,139606459452,139596693827,0,10685),
   (0,133208397577,132964256952,0,9069),
   (0,139332241327,133228725702,0,16594),
   (0,145964741327,145954975702,0,1166),
   (0,151549835702,145446320077,0,354),
   (0,139342430077,133238914452,0,256),
   (0,151813946952,151804181327,0,28),
   (0,151711815728,151711815727,0,413),
   (0,107024721977,107024706352,0,2305),
   (0,145960268852,145960253227,0,2741),
   (0,145453221977,145452831352,0,217),
   (0,145639159477,145395018852,0,4141),
   (0,139087596977,139087206352,0,48),
   (0,114104800727,114104800102,0,3260),
   (0,131214565727,131204800102,0,3423),
   (0,133168081352,132923940727,0,707),
   (0,139321206352,139320815727,0,16244),
   (0,145923550102,145679409477,0,1658),
   (0,150765362602,144661846977,0,2046),
   (0,139584128227,139584112602,0,157),
   (0,131977862603,131977862602,0,8222),
   (0,131703268852,131459128227,0,383),
   (0,144428659477,144428268852,0,9154),
   (0,145923206352,145923190727,0,10506),
   (0,132953675102,126850159477,0,1),
   (0,151811878227,145708362602,0,2071),
   (0,139321269477,139321268852,0,5),
   (0,152047440727,145943925102,0,4133),
   (0,145446284478,145446284477,0,400),
   (0,152027956352,145924440727,0,4124),
   (0,120462613227,120462222602,0,299),
   (0,119495816352,113392300727,0,1305),
   (0,150521597602,144418081977,0,1148),
   (0,133188410102,133188394477,0,3),
   (0,145923956977,145923941352,0,21),
   (0,133206769477,132962628852,0,7966),
   (0,126605597603,126605597602,0,29583),
   (0,132963410103,132963410102,0,33404),
   (0,145415753852,145415363227,0,4576),
   (0,138050925727,131947410102,0,439),
   (0,120502488227,120258347602,0,2086),
   (0,126616550752,126616550727,0,4379),
   (0,143930628852,143930238227,0,4162),
   (0,133198597602,132954456977,0,3695),
   (0,132456035727,132456035102,0,5097),
   (0,144693535102,138590019477,0,3358),
   (0,132994331977,132984566352,0,6181),
   (0,132984988227,132984597602,0,45482),
   (0,144398176352,138294660727,0,2778),
   (0,144906395102,144906379477,0,7325),
   (0,114174738852,114164973227,0,325),
   (0,152048176352,145944660727,0,4120),
   (0,132455614477,132455613852,0,25878),
   (0,152280223227,152036082602,0,2068),
   (0,152312645102,152068504477,0,6181),
   (0,151791957602,145688441977,0,2071),
   (0,119770488852,113666973227,0,1076),
   (0,126881426352,126637285727,0,6290),
   (0,151803707602,145700191977,0,2057),
   (0,151051410727,144947895102,0,2059),
   (0,145658348852,139554833227,0,4142),
   (0,126625926977,126616161352,0,1782),
   (0,88744692603,88744692602,0,3),
   (0,132729458228,132729458227,0,25913),
   (0,139098208227,139088442602,0,5986),
   (0,114165801977,113921661352,0,656),
   (0,139322067627,139322067602,0,6),
   (0,145700208228,145700208227,0,62347),
   (0,125863833853,125863833852,0,9752),
   (0,139565786977,139321646352,0,2668),
   (0,139331037602,139331036977,0,10324),
   (0,133248615102,133238849477,0,2194),
   (0,145456443227,145456052602,0,6883),
   (0,152321708852,152311943227,0,2055),
   (0,144927521977,144927131352,0,3658),
   (0,145688866352,145688865727,0,9773),
   (0,126890834477,126881068852,0,2365),
   (0,151560037602,145456521977,0,2045),
   (0,114175601352,114175600727,0,1206),
   (0,133239303852,132995163227,0,6593),
   (0,139351788852,133248273227,0,64),
   (0,152068586352,145965070727,0,8185),
   (0,152322150102,152312384477,0,2056),
   (0,138323550752,132220035127,0,19),
   (0,152239957002,152230191377,0,36),
   (0,132729019502,132728628877,0,3965),
   (0,150542300752,150541910127,0,66),
   (0,152037222627,145933707002,0,4138),
   (0,144427472628,144427472627,0,8078),
   (0,145668113252,145668097627,0,3830),
   (0,126616145127,126616144502,0,14447),
   (0,133229035752,133229035127,0,806),
   (0,139574363252,139330222627,0,784),
   (0,126635691377,126625925752,0,3347),
   (0,151549753877,145446238252,0,2064),
   (0,126879847627,126635707002,0,3743),
   (0,131723613253,131723613252,0,389),
   (0,120533378877,120532988252,0,605),
   (0,150797066377,144693550752,0,1450),
   (0,151813878877,145710363252,0,953),
   (0,144388410777,144388410752,0,11),
   (0,131957160777,131957160752,0,4850),
   (0,138822785777,138822785752,0,7631),
   (0,120279035752,114175520127,0,670),
   (0,107562645127,101459129502,0,364),
   (0,139311082652,139311082627,0,41428),
   (0,132964598252,132964207627,0,4131),
   (0,150756410752,144652895127,0,2069),
   (0,125874379502,119770863877,0,132),
   (0,150288067002,150278301377,0,71),
   (0,152281035752,152036895127,0,2064),
   (0,150797067002,144693551377,0,2054),
   (0,145670145127,139566629502,0,3744),
   (0,131957177002,125853661377,0,241),
   (0,120268130127,120268114502,0,10264),
   (0,132964598877,132720458252,0,26),
   (0,138842348877,132738833252,0,128),
   (0,145200552002,145190786377,0,4125),
   (0,126625958252,126616192627,0,411),
   (0,150542380127,144438864502,0,1982),
   (0,126881473877,126637333252,0,6204),
   (0,145659162002,145659146377,0,11942),
   (0,145954458877,145710318252,0,14369),
   (0,133238068252,132993927627,0,4123),
   (0,120523662002,120523646377,0,1768),
   (0,151753303252,145649787627,0,2064),
   (0,126383006377,126382615752,0,2064),
   (0,144917382002,138813866377,0,607),
   (0,120533428878,120533428877,0,149),
   (0,145202180127,139098664502,0,85),
   (0,145189192027,145179426402,0,4097),
   (0,150766145152,144662629527,0,2073),
   (0,152261067027,152016926402,0,2063),
   (0,101449363902,101205223277,0,16189),
   (0,133227098277,132982957652,0,2067),
   (0,138843504527,132739988902,0,772),
   (0,131723598277,125620082652,0,2069),
   (0,151802504527,145698988902,0,2059),
   (0,120532988902,120532598277,0,1563),
   (0,133208785777,132964645152,0,2054),
   (0,145456067027,145446301402,0,38330),
   (0,107298973902,107054833277,0,159),
   (0,138822802052,138822802027,0,9248),
   (0,120279442652,120279052027,0,255),
   (0,132982974527,132982973902,0,1374),
   (0,151304067652,145200552027,0,2060),
   (0,126889630152,126879864527,0,2103),
   (0,151772848902,145669333277,0,2056),
   (0,138844380152,132740864527,0,2070),
   (0,126889615152,126879849527,0,2064),
   (0,150522443277,144418927652,0,2067),
   (0,132984162652,132984162027,0,10244),
   (0,152261537027,152017396402,0,2049),
   (0,126382209527,126372443902,0,2424),
   (0,145425600152,145425584527,0,16017),
   (0,132720507027,132720116402,0,10486),
   (0,145201788277,145192022652,0,5708),
   (0,139596727027,139352586402,0,4096),
   (0,131469286428,131469286427,0,967),
   (0,151293895802,145190380177,0,2065),
   (0,152312661427,152312645802,0,4),
   (0,133227505177,132983364552,0,2061),
   (0,152068520802,145965005177,0,8194),
   (0,132993927052,132984161427,0,6199),
   (0,151294739552,145191223927,0,2051),
   (0,151557193302,145453677677,0,833),
   (0,152027115177,145923599552,0,4110),
   (0,126860724552,126616583927,0,2061),
   (0,150786912052,144683396427,0,2059),
   (0,107553693928,107553693927,0,158),
   (0,132994318927,132984553302,0,6162),
   (0,133247865802,133238100177,0,2058),
   (0,138844335177,138843944552,0,3050),
   (0,151295132677,145191617052,0,2048),
   (0,126596646452,126596255827,0,77),
   (0,126890005827,126880240202,0,2128),
   (0,145922833952,145678693327,0,6173),
   (0,132993552702,132983787077,0,6146),
   (0,139606490202,139596724577,0,2048),
   (0,120533381452,120523615827,0,2058),
   (0,120533022702,120533022077,0,1075),
   (0,133218944577,132974803952,0,2054),
   (0,126881070202,126636929577,0,4116),
   (0,145161115852,144916975227,0,528),
   (0,126372850227,126372459602,0,3610),
   (0,139595928352,139351787727,0,4096),
   (0,132984195227,132984194602,0,47973),
   (0,151305695227,145202179602,0,2048),
   (0,139595507127,139351366502,0,4096),
   (0,139566617127,139322476502,0,2048),
   (0,126383023402,120279507777,0,546),
   (0,145201789677,145192024052,0,8189),
   (0,150735643853,150735253228,0,2285),
   (0,138782518853,138772753228,0,2011),
   (0,126087596978,125843456353,0,1146),
   (0,126361815728,126361425103,0,21),
   (0,144682518853,144438378228,0,25),
   (0,152057518853,145954003228,0,4136),
   (0,126614565728,120511050103,0,3578),
   (0,126624721978,120521206353,0,10386),
   (0,131967690728,131967300103,0,19810),
   (0,139565737603,139321596978,0,2090),
   (0,114125128228,114124737603,0,112),
   (0,119769659478,113666143853,0,1530),
   (0,126362237603,120258721978,0,2216),
   (0,151305206353,145201690728,0,2064),
   (0,113412643853,107309128228,0,1891),
   (0,139067721978,138823581353,0,3069),
   (0,138803284478,138559143853,0,2078),
   (0,139321643853,139077503228,0,6),
   (0,151274393853,145170878228,0,2068),
   (0,151803300103,145699784478,0,2063),
   (0,151559956353,145456440728,0,2057),
   (0,152292018853,152047878228,0,2056),
   (0,114124331978,113880191353,0,4824),
   (0,131956753853,125853238228,0,1252),
   (0,151761831978,145658316353,0,2072),
   (0,133227456978,132983316353,0,2053),
   (0,118753645103,118753644478,0,1310),
   (0,132923956978,126820441353,0,106),
   (0,145385300728,145385285103,0,4),
   (0,151303644478,145200128853,0,2071),
   (0,152301691353,152057550728,0,2062),
   (0,144662660103,144662644478,0,10180),
   (0,145893894478,145649753853,0,6209),
   (0,138315394478,138315003853,0,4771),
   (0,152251331978,152007191353,0,2069),
   (0,152006816353,145903300728,0,4130),
   (0,151803300728,145699785103,0,2067),
   (0,145700191378,145700191353,0,5110),
   (0,145690457003,145690456978,0,16),
   (0,119759504478,113655988853,0,1270),
   (0,151791145103,145687629478,0,2072),
   (0,152309504478,152065363853,0,4121),
   (0,126332176353,120228660728,0,4166),
   (0,139545457603,139301316978,0,2071),
   (0,145669286353,145669285728,0,11895),
   (0,151020082603,144916566978,0,2072),
   (0,132729848853,132729848228,0,56),
   (0,138588848228,132485332603,0,4562),
   (0,145456035728,145446270103,0,47856),
   (0,132730285728,132720520103,0,273),
   (0,145446348228,145446332603,0,64842),
   (0,107299364478,107055223853,0,668),
   (0,132231786353,132222020728,0,7228),
   (0,119760317603,113656801978,0,625),
   (0,145405630103,139302114478,0,1086),
   (0,132954473853,132954083228,0,9264),
   (0,139576739478,139332598853,0,3874),
   (0,151793942603,145690426978,0,2056),
   (0,145954911353,145710770728,0,24714),
   (0,120248990103,114145474478,0,377),
   (0,139332583853,139332193228,0,34942),
   (0,139097052603,139087286978,0,2204),
   (0,145904099478,145659958853,0,6176),
   (0,151559193228,145455677603,0,2060),
   (0,107807600103,107563459478,0,4861),
   (0,152272053228,152027912603,0,2057),
   (0,139352537603,139342771978,0,22303),
   (0,152311943853,152067803228,0,4119),
   (0,132994335103,132984569478,0,6146),
   (0,151549053853,145445538228,0,2051),
   (0,145709195103,139605679478,0,3351),
   (0,132486555103,126383039478,0,8176),
   (0,152038149478,145934633853,0,4083),
   (0,119007144503,112903628878,0,591),
   (0,139027066378,138782925753,0,6278),
   (0,126605582003,126361441378,0,4045),
   (0,151508707003,145405191378,0,529),
   (0,145680191378,139576675753,0,163),
   (0,145667707003,139564191378,0,325),
   (0,152308722628,152064582003,0,1518),
   (0,120522394503,120278253878,0,4164),
   (0,132740753878,126637238253,0,613),
   (0,152308738253,152064597628,0,699),
   (0,138832957003,132729441378,0,3102),
   (0,152321238253,152311472628,0,2063),
   (0,145200160128,139096644503,0,409),
   (0,143930645128,143930644503,0,724),
   (0,152300566378,152056425753,0,1565),
   (0,145201363253,139097847628,0,618),
   (0,152047097628,145943582003,0,3739),
   (0,150989973253,144886457628,0,2079),
   (0,151986457628,145882942003,0,4147),
   (0,113901301403,113901301378,0,4566),
   (0,120523567003,120279426378,0,279),
   (0,150795067003,144691551378,0,2071),
   (0,139330614503,139330613878,0,16115),
   (0,145190770129,145190770128,0,86276),
   (0,132944301378,132943910753,0,6619),
   (0,138579848253,138579457628,0,6764),
   (0,126118535753,126118145128,0,13687),
   (0,132984551379,132984551378,0,71374),
   (0,139351754503,133248238878,0,13),
   (0,145680317003,145680301378,0,2984),
   (0,132455223878,126351708253,0,79),
   (0,138559520753,132456005128,0,352),
   (0,133229052003,132984911378,0,1874),
   (0,132954067629,132954067628,0,46510),
   (0,152261880128,152017739503,0,2057),
   (0,145425192628,145425177003,0,9415),
   (0,120533411378,120533395753,0,1014),
   (0,107563052628,101459537003,0,55),
   (0,145932974503,145688833878,0,6166),
   (0,152065412003,145961896378,0,6175),
   (0,151050193253,144946677628,0,2056),
   (0,139606099503,139596333878,0,2050),
   (0,152017756378,145914240753,0,4098),
   (0,139595522003,139351381378,0,4097),
   (0,145201366378,139097850753,0,1422),
   (0,132994742003,132984976378,0,14389),
   (0,143909895153,137806379528,0,1128),
   (0,139300910778,139291145153,0,17),
   (0,132700129528,132455988903,0,1179),
   (0,139078254529,139078254528,0,950),
   (0,139574363903,139330223278,0,2063),
   (0,114164989528,114164988903,0,3),
   (0,145944285778,145943895153,0,2065),
   (0,126889613903,126879848278,0,2066),
   (0,144418926403,138315410778,0,138),
   (0,145445879528,145445488903,0,12241),
   (0,132995113903,126891598278,0,192),
   (0,151814285778,145710770153,0,2052),
   (0,150795067653,144691552028,0,2064),
   (0,144428661428,144428661403,0,20),
   (0,145446239528,145445848903,0,24282),
   (0,138813833278,138813442653,0,4480),
   (0,145669692654,145669692653,0,37154),
   (0,138569723903,138569708278,0,4055),
   (0,139350973903,139341208278,0,15444),
   (0,139098692653,139098677028,0,5202),
   (0,139340802653,139340787028,0,17789),
   (0,113666974528,107563458903,0,2067),
   (0,145670099528,139566583903,0,3800),
   (0,152017787028,145914271403,0,4098),
   (0,145659943903,145659553278,0,863),
   (0,139595506403,139351365778,0,4095),
   (0,139331444528,139321678903,0,8506),
   (0,139606866403,139597100778,0,4095),
   (0,139607320778,139607305153,0,2049),
   (0,151977098928,145873583303,0,4115),
   (0,150786473928,144682958303,0,2066),
   (0,145150942679,145150942678,0,1),
   (0,120522817678,120278677053,0,4128),
   (0,126870098928,126625958303,0,2061),
   (0,145679098928,145434958303,0,3234),
   (0,107055240203,107055240178,0,2092),
   (0,145190396453,145190396428,0,36461),
   (0,132211896428,126108380803,0,18),
   (0,152017365178,145913849553,0,4099),
   (0,132740052678,132730287053,0,3000),
   (0,144429084554,144429084553,0,18),
   (0,132486522053,132486131428,0,1293),
   (0,113911522678,107808007053,0,4093),
   (0,120279522703,120279522678,0,20403),
   (0,145192039553,145192023928,0,30495),
   (0,144673208953,144672818328,0,1938),
   (0,151793521453,145690005828,0,2053),
   (0,114175958953,114175568328,0,1078),
   (0,120279115828,120279115203,0,5525),
   (0,139057990828,138813850203,0,1177),
   (0,126372865828,126372850203,0,645),
   (0,114155663328,113911522703,0,4),
   (0,138590069578,132486553953,0,6172),
   (0,139098664578,139098273953,0,2386),
   (0,152056037728,145952522103,0,4096),
   (0,133239256478,132995115853,0,6161),
   (0,145904100853,145659960228,0,6163),
   (0,139556460853,139312320228,0,10794),
   (0,144429100878,144184960253,0,477),
   (0,145426007128,145181866503,0,753),
   (0,139332664628,139332649003,0,54939),
   (0,139332258428,139332258403,0,67619),
   (0,76018863254,75774722629,0,7078),
   (0,82132535129,76029019504,0,14742),
   (0,144154410129,138050894504,0,174),
   (0,126625503879,120521988254,0,1656),
   (0,126636832004,126636441379,0,1255),
   (0,139290753879,139280988254,0,379),
   (0,139300910129,133197394504,0,1295),
   (0,145151316379,145151300754,0,19),
   (0,145689192004,145689191379,0,1005),
   (0,114164207629,114164207004,0,221),
   (0,150532175754,144428660129,0,1868),
   (0,145455613254,145455222629,0,12),
   (0,132475941379,132475550754,0,747),
   (0,151803285129,145699769504,0,1088),
   (0,144693535129,144693144504,0,406),
   (0,145699019504,145689253879,0,2193),
   (0,152312722629,152312707004,0,8),
   (0,150980207654,150980207629,0,6),
   (0,131722785754,131713020129,0,219),
   (0,151049348254,144945832629,0,2062),
   (0,145181379504,139077863879,0,4119),
   (0,132718895129,132709129504,0,94),
   (0,151537645129,145434129504,0,2072),
   (0,139312254504,139068113879,0,2579),
   (0,145912660754,145668520129,0,6196),
   (0,133218520129,132974379504,0,2061),
   (0,132720098279,132720098254,0,25148),
   (0,132993551379,126890035754,0,42),
   (0,152047082629,145943567004,0,4120),
   (0,94838036379,88734520754,0,2354),
   (0,144906786379,138803270754,0,685),
   (0,139350927004,139341161379,0,13712),
   (0,151029848879,144926333254,0,2066),
   (0,139565786379,139321645754,0,2058),
   (0,126625958254,126616192629,0,1908),
   (0,145405661379,145161520754,0,104),
   (0,139097880129,132994364504,0,1),
   (0,138588833879,132485318254,0,651),
   (0,150034162004,143930646379,0,1083),
   (0,120533771379,120533380754,0,951),
   (0,139088490129,139088099504,0,8825),
   (0,145669334504,145669318879,0,16161),
   (0,132984569504,132984568879,0,31497),
   (0,151558007004,145454491379,0,2048),
   (0,126372867004,126128726379,0,141),
   (0,139586978254,139342837629,0,2048),
   (0,137318504529,137318488904,0,609),
   (0,144184504529,144184113904,0,7102),
   (0,132973957655,132973957654,0,9),
   (0,138304832654,132201317029,0,1046),
   (0,126127488904,120023973279,0,4),
   (0,114175145779,114175145154,0,1776),
   (0,114145473279,114145082654,0,1),
   (0,151274770154,145171254529,0,2062),
   (0,145903301404,145659160779,0,6159),
   (0,145456426404,145456035779,0,40119),
   (0,151031067029,144927551404,0,2054),
   (0,139352973279,139352582654,0,19518),
   (0,132982567654,126879052029,0,1382),
   (0,126616552029,126616161404,0,2243),
   (0,145944302029,145944286404,0,1),
   (0,151997036404,145893520779,0,4129),
   (0,145200942654,139097427029,0,1704),
   (0,120268927054,120268927029,0,21136),
   (0,114175583279,114165817654,0,776),
   (0,139353005154,133249489529,0,20),
   (0,139350552654,133247037029,0,8),
   (0,107563458905,107563458904,0,2442),
   (0,126637287029,126636896404,0,8241),
   (0,126890833904,126881068279,0,2059),
   (0,145415803279,145415412654,0,5681),
   (0,139331850154,139331834529,0,4832),
   (0,151284569529,145181053904,0,2050),
   (0,151295553904,145192038279,0,2048),
   (0,133229149529,132985008904,0,2052),
   (0,119750536429,113647020804,0,1843),
   (0,132466161429,132222020804,0,1548),
   (0,145873598929,145629458304,0,5846),
   (0,132954458304,132710317679,0,2644),
   (0,126372052054,126362286429,0,3),
   (0,151753317679,145649802054,0,2055),
   (0,139098661429,139098270804,0,4376),
   (0,120512662054,120268521429,0,1169),
   (0,152057193304,145953677679,0,4106),
   (0,151792365179,145688849554,0,2049),
   (0,145914255804,145670115179,0,6143),
   (0,152241193929,151997053304,0,994),
   (0,132720116429,132720115804,0,15327),
   (0,144693584554,138590068929,0,4115),
   (0,145181850804,145181460179,0,7615),
   (0,139576788929,139332648304,0,2048),
   (0,151527896454,145424380829,0,2060),
   (0,126890396454,126880630829,0,2057),
   (0,144927131454,144927130829,0,90013),
   (0,145425974579,145425583954,0,5579),
   (0,126850568954,126606428329,0,3616),
   (0,144429100229,144429100204,0,14512),
   (0,139352162704,133248647079,0,1),
   (0,132720523329,132720522704,0,8975),
   (0,138844367079,138843976454,0,6011),
   (0,133227522104,132983381479,0,2984),
   (0,151548240854,145444725229,0,2048),
   (0,139353006479,133249490854,0,31),
   (0,133238882104,132994741479,0,4111),
   (0,145201398979,145191633354,0,4075),
   (0,150542788379,144439272754,0,1740),
   (0,145914289004,145670148379,0,6145),
   (0,120533429654,120523664029,0,10399),
   (0,139098290304,139088524679,0,14757),
   (0,145413801405,139310285780,0,4129),
   (0,143930207655,137826692030,0,4128),
   (0,151040363905,144936848280,0,2061),
   (0,107308738905,101205223280,0,3230),
   (0,145443895155,139340379530,0,4131),
   (0,133247801405,133238035780,0,2055),
   (0,113413051405,107309535780,0,873),
   (0,145689238905,145689223280,0,32551),
   (0,152016973280,145913457655,0,4111),
   (0,139556442030,139312301405,0,10449),
   (0,145456457655,145456067030,0,45311),
   (0,151966942655,145863427030,0,1172),
   (0,145659130155,145658739530,0,51),
   (0,139322411405,139322020780,0,12459),
   (0,151303286405,145199770780,0,2061),
   (0,139350942655,133247427030,0,1),
   (0,145444317655,145434552030,0,705),
   (0,126890036405,126880270780,0,2057),
   (0,139586958280,139342817655,0,2049),
   (0,145707974530,145698208905,0,14395),
   (0,132222052655,132221662030,0,770),
   (0,139576349530,139332208905,0,2049),
   (0,151304896405,145201380780,0,2048),
   (0,132993537655,126890022030,0,1),
   (0,151295115780,145191600155,0,2054),
   (0,120269335180,120269335155,0,6144),
   (0,139312320155,133208804530,0,3142),
   (0,100697411431,100697411430,0,590),
   (0,107563036430,101459520805,0,6432),
   (0,139341161430,139097020805,0,7303),
   (0,151273989555,145170473930,0,2063),
   (0,152261098930,152016958305,0,2056),
   (0,126625958305,126381817680,0,1116),
   (0,132485739555,126382223930,0,926),
   (0,126881489555,126637348930,0,8259),
   (0,138832990180,138832974555,0,11676),
   (0,151813833930,145710318305,0,2052),
   (0,152251740180,152007599555,0,2055),
   (0,139586521430,139342380805,0,2047),
   (0,126889631430,126879865805,0,2228),
   (0,152290428305,152046287680,0,2048),
   (0,139352584555,139342818930,0,14340),
   (0,151295522680,145192007055,0,2048),
   (0,151051008305,144947492680,0,2052),
   (0,145395474581,145395474580,0,29327),
   (0,145201724580,145191958955,0,36582),
   (0,144693146455,144683380830,0,1585),
   (0,145171693330,144927552705,0,426),
   (0,152309553330,152065412705,0,832),
   (0,145200584580,145190818955,0,4098),
   (0,139352959580,133249443955,0,3),
   (0,120523647706,120523647705,0,54069),
   (0,139606101455,139596335830,0,2050),
   (0,150786506480,144682990855,0,2061),
   (0,139097459605,139087693980,0,3366),
   (0,126880272730,126636132105,0,4117),
   (0,139352960230,133249444605,0,4),
   (0,138844383980,132740868355,0,3839),
   (0,126636929005,120533413380,0,5176),
   (0,151305726505,145202210880,0,2048),
   (0,132995179655,132995164030,0,6350),
   (0,145202212830,145202212205,0,2483),
   (0,132943911431,132943895806,0,1152),
   (0,133218114556,132973973931,0,1714),
   (0,126606020806,120502505181,0,4444),
   (0,139350942681,133247427056,0,2),
   (0,145707989556,139604473931,0,7457),
   (0,114165817681,113921677056,0,469),
   (0,137826724556,137816958931,0,1236),
   (0,144429083931,144429068306,0,3),
   (0,131977521431,125874005806,0,24),
   (0,139351740181,139341974556,0,6146),
   (0,126891224556,126881458931,0,2221),
   (0,145679100181,145679084556,0,19723),
   (0,139097850181,132994334556,0,1),
   (0,120269335206,120269335181,0,12142),
   (0,139556460806,139312320181,0,4684),
   (0,125365787082,125365787081,0,1521),
   (0,144673208956,144429068331,0,9971),
   (0,120258771456,120014630831,0,681),
   (0,126891193331,126881427706,0,1750),
   (0,139606068331,139596302706,0,2048),
   (0,139321662731,139321662706,0,27492),
   (0,151773240831,145669725206,0,2049),
   (0,132475975831,132231835206,0,1473),
   (0,151285382081,145181866456,0,2048),
   (0,133239289581,132995148956,0,5123),
   (0,139350959606,133247443981,0,17),
   (0,145202147106,145201756481,0,1335),
   (0,145415835231,145415819606,0,5200),
   (0,132964663981,126861148356,0,36),
   (0,138081444631,131977929006,0,2872),
   (0,145670147756,145426007131,0,6055),
   (0,139352180256,139342414631,0,6147),
   (0,144947883406,138844367781,0,2279),
   (0,113647037082,113402896457,0,389),
   (0,132475958957,132475943332,0,1),
   (0,114174787082,114165021457,0,2119),
   (0,150786521457,144683005832,0,2057),
   (0,133239287082,132995146457,0,6157),
   (0,138843537707,138833772082,0,2344),
   (0,144937318957,144927553332,0,3),
   (0,144947069582,138843553957,0,823),
   (0,114176007707,114175992082,0,8799),
   (0,113911115857,107807600232,0,1702),
   (0,113667381482,107563865857,0,1413),
   (0,133229115857,132984975232,0,2053),
   (0,133249022732,133239257107,0,4103),
   (0,139586929607,139342788982,0,2048),
   (0,152300194632,152056054007,0,2047),
   (0,132720523407,132720523382,0,2242),
   (0,139597150257,139353009632,0,8195),
   (0,133249494032,133249493407,0,90),
   (0,139331037733,139086897108,0,311),
   (0,151802147108,145698631483,0,2048),
   (0,132222069608,131977928983,0,1761),
   (0,133248647733,133238882108,0,2049),
   (0,139586164608,139342023983,0,2048),
   (0,139596679008,139352538383,0,4097),
   (0,126383039008,120279523383,0,4356),
   (0,151051382783,144947867158,0,1255),
   (0,139352977183,139352586558,0,8194),
   (0,139342772759,139342382134,0,16635),
   (0,144947492134,144937726509,0,2613),
   (0,139342789034,139098648409,0,1129),
   (0,133249477184,133249086559,0,4),
   (0,151285383410,145181867785,0,2048),
   (0,139353010335,133249494710,0,111),
   (1,141896141900,0,0,4771),
   (1,145168016900,0,0,3030),
   (1,151555516900,0,0,3176),
   (1,139603563775,0,0,3620),
   (1,133238720025,0,0,2418),
   (1,150285610650,0,0,2252),
   (1,133157876275,0,0,4226),
   (1,151791860650,0,0,1357),
   (1,151008282525,0,0,980),
   (1,144144220025,0,0,1617),
   (1,132993048150,0,0,1001),
   (1,150530173150,0,0,1182),
   (1,151263766900,0,0,453),
   (1,139322360650,0,0,2284),
   (1,152308313775,0,0,2654),
   (1,145425501275,0,0,1333),
   (1,151547001275,0,0,663),
   (1,145191923150,0,0,2483),
   (1,145913423150,0,0,2002),
   (1,145922813775,0,0,1457),
   (1,151772438775,0,0,1746),
   (1,132485735650,0,0,2159),
   (1,139098251275,0,0,3078),
   (1,149005923775,0,0,3724),
   (1,143411001900,0,0,2521),
   (1,133245767525,0,0,5399),
   (1,126382486275,0,0,5279),
   (1,150481330025,0,0,756),
   (1,145921564400,0,0,1657),
   (1,126861017525,0,0,2403),
   (1,152200486275,0,0,3365),
   (1,145893064400,0,0,3174),
   (1,152292283150,0,0,2163),
   (1,133246205025,0,0,1797),
   (1,151783705025,0,0,1613),
   (1,139350126900,0,0,3449),
   (1,145873189400,0,0,4425),
   (1,151802486275,0,0,1980),
   (1,126616955025,0,0,2456),
   (1,145669314400,0,0,1826),
   (1,152027142525,0,0,1811),
   (1,145933814400,0,0,2872),
   (1,133215315025,0,0,1719),
   (1,150755549400,0,0,486),
   (1,150542268150,0,0,788),
   (1,144944236900,0,0,2134),
   (1,151293065025,0,0,1051),
   (1,145709080650,0,0,1908),
   (1,150277455650,0,0,499),
   (1,145708705650,0,0,915),
   (1,144418486900,0,0,347),
   (1,151549736900,0,0,1183),
   (1,145962252525,0,0,2401),
   (1,145893908775,0,0,2445),
   (1,152299783775,0,0,1876),
   (1,139585346275,0,0,2591),
   (1,145944346275,0,0,1362),
   (1,145139550025,0,0,1001),
   (1,145629003150,0,0,976),
   (1,151558300025,0,0,2131),
   (1,145921596900,0,0,1897),
   (1,151030971900,0,0,790),
   (1,145423956275,0,0,345),
   (1,151548956275,0,0,649),
   (1,145649753150,0,0,695),
   (1,145903284400,0,0,1034),
   (1,145170878150,0,0,1001),
   (1,120024800025,0,0,650),
   (1,145943565650,0,0,1979),
   (1,150003238150,0,0,1990),
   (1,145883316275,0,0,1633),
   (1,152291910025,0,0,2045),
   (1,144682550650,0,0,1247),
   (1,150795066275,0,0,1412),
   (1,126890769400,0,0,2838),
   (1,139575941275,0,0,1492),
   (1,126128691275,0,0,2634),
   (1,152017769400,0,0,2537),
   (1,139596316275,0,0,2734),
   (1,152240363775,0,0,1789),
   (1,126636848150,0,0,3796),
   (1,152045848150,0,0,1034),
   (1,145161098150,0,0,852),
   (1,151752910650,0,0,2752),
   (1,132466207525,0,0,2386),
   (1,139576379400,0,0,2285),
   (1,143422020650,0,0,2990),
   (1,152309130025,0,0,3382),
   (1,145709520650,0,0,1797),
   (1,120268911275,0,0,1487),
   (1,145932598775,0,0,2061),
   (1,133227926900,0,0,1854),
   (1,151305676900,0,0,2668),
   (1,151254458775,0,0,1568),
   (1,151538833775,0,0,1284),
   (1,113921661900,0,0,3711),
   (1,151773630650,0,0,1707),
   (1,151559208775,0,0,1080),
   (1,152007209400,0,0,2043),
   (1,151529100025,0,0,1800),
   (1,139088115650,0,0,2281),
   (1,144937303775,0,0,1445),
   (1,152017803775,0,0,2744),
   (1,152310757525,0,0,2762),
   (1,152271711275,0,0,1754),
   (1,152322149400,0,0,1923),
   (1,151447720675,0,0,3291),
   (1,133186783175,0,0,2010),
   (1,133236783175,0,0,2213),
   (1,142902814425,0,0,1489),
   (1,151487580050,0,0,786),
   (1,132982892550,0,0,1159),
   (1,150715720675,0,0,3658),
   (1,133216501925,0,0,1050),
   (1,145952439425,0,0,1899),
   (1,151488001925,0,0,1188),
   (1,139311830050,0,0,927),
   (1,144408330050,0,0,955),
   (1,152056376925,0,0,883),
   (1,145444283175,0,0,822),
   (1,120532189425,0,0,1588),
   (1,152241580050,0,0,3561),
   (1,120523626925,0,0,1209),
   (1,152038111300,0,0,2347),
   (1,151448127550,0,0,3107),
   (1,152259455675,0,0,1651),
   (1,120025080675,0,0,998),
   (1,144143846300,0,0,1392),
   (1,150287596300,0,0,910),
   (1,151804002550,0,0,2323),
   (1,152035268175,0,0,351),
   (1,133239174425,0,0,626),
   (1,144672783800,0,0,449),
   (1,145941549425,0,0,1525),
   (1,150033752550,0,0,907),
   (1,139311502550,0,0,1310),
   (1,144693158800,0,0,1051),
   (1,139332643175,0,0,380),
   (1,142913378175,0,0,1650),
   (1,144652831300,0,0,835),
   (1,152321190675,0,0,2366),
   (1,139339956300,0,0,795),
   (1,152057534425,0,0,110),
   (1,139555596925,0,0,638),
   (1,144428268800,0,0,510),
   (1,150278284425,0,0,1188),
   (1,151811893800,0,0,1),
   (1,145445128175,0,0,628),
   (1,152058081300,0,0,1577),
   (1,145961050675,0,0,2261),
   (1,150794660050,0,0,1454),
   (1,143666160050,0,0,2597),
   (1,152027894425,0,0,1),
   (1,133249410050,0,0,1834),
   (1,152322113175,0,0,1600),
   (1,126372785675,0,0,1),
   (1,152311098175,0,0,20),
   (1,120533004425,0,0,1),
   (1,145436176300,0,0,579),
   (1,126342333175,0,0,3394),
   (1,138579833175,0,0,2965),
   (1,133188442550,0,0,1271),
   (1,152312661300,0,0,2764),
   (1,152321270675,0,0,1321),
   (1,139351770675,0,0,613),
   (1,145150943175,0,0,664),
   (1,126891568175,0,0,54),
   (1,145415427550,0,0,1),
   (1,145710380675,0,0,1),
   (1,126382600050,0,0,2631),
   (1,145943553175,0,0,966),
   (1,152038131300,0,0,1997),
   (1,144947085050,0,0,559),
   (1,151304898175,0,0,2278),
   (1,145689680050,0,0,783),
   (1,145944790675,0,0,1317),
   (1,144426643200,0,0,1270),
   (1,133197346325,0,0,995),
   (1,151529377575,0,0,2056),
   (1,151526658825,0,0,786),
   (1,145414940075,0,0,45),
   (1,139563783825,0,0,2127),
   (1,144936440075,0,0,68),
   (1,143422002575,0,0,1343),
   (1,139596611950,0,0,2283),
   (1,151050533825,0,0,1561),
   (1,151051330700,0,0,2098),
   (1,151529471325,0,0,1615),
   (1,145171690075,0,0,2189),
   (1,126891658825,0,0,4214),
   (1,150003612575,0,0,1436),
   (1,126880175075,0,0,1425),
   (1,144417690700,0,0,608),
   (1,132739956325,0,0,2299),
   (1,150541534450,0,0,723),
   (1,151498971950,0,0,788),
   (1,152302112575,0,0,1678),
   (1,150288471950,0,0,1956),
   (1,145924050075,0,0,1601),
   (1,143421597575,0,0,1475),
   (1,145415738200,0,0,1881),
   (1,120531769450,0,0,2129),
   (1,139545456950,0,0,1),
   (1,150522425700,0,0,931),
   (1,133247441325,0,0,2450),
   (1,126128722575,0,0,2831),
   (1,152301816325,0,0,919),
   (1,152027863825,0,0,2101),
   (1,145923207575,0,0,1),
   (1,152302129450,0,0,565),
   (1,152292410700,0,0,1),
   (1,131713426950,0,0,1788),
   (1,113921630075,0,0,2970),
   (1,132944301950,0,0,629),
   (1,126606426950,0,0,1259),
   (1,126616598825,0,0,2),
   (1,138590067575,0,0,1637),
   (1,131967740075,0,0,1216),
   (1,126880255700,0,0,4),
   (1,150797083825,0,0,1713),
   (1,145698225075,0,0,1897),
   (1,139341209450,0,0,815),
   (1,145965053200,0,0,2455),
   (1,120523631950,0,0,1139),
   (1,145965085075,0,0,576),
   (1,139586570075,0,0,2048),
   (1,151814351950,0,0,2374),
   (1,151741112600,0,0,1452),
   (1,145170018850,0,0,531),
   (1,139505190725,0,0,2470),
   (1,152309487600,0,0,1336),
   (1,139350518850,0,0,28),
   (1,145952893850,0,0,1),
   (1,120279487600,0,0,1),
   (1,145456112600,0,0,522),
   (1,132738785100,0,0,1007),
   (1,151762628850,0,0,1),
   (1,139320863225,0,0,1),
   (1,114175566350,0,0,1357),
   (1,126871316350,0,0,21),
   (1,145434895100,0,0,1),
   (1,152058348225,0,0,1),
   (1,138081426350,0,0,1),
   (1,145963098225,0,0,1),
   (1,151000145725,0,0,2338),
   (1,145668895725,0,0,6),
   (1,139584536350,0,0,4),
   (1,119770880100,0,0,722),
   (1,151558411350,0,0,1),
   (1,126889224475,0,0,4),
   (1,132993146350,0,0,1),
   (1,133249021350,0,0,1),
   (1,144184943850,0,0,3368),
   (1,138579881350,0,0,1559),
   (1,151051396975,0,0,1),
   (1,152320506975,0,0,1),
   (1,133248678850,0,0,1),
   (1,152322882600,0,0,2451),
   (1,145954540100,0,0,1159),
   (1,95091128875,0,0,1457),
   (1,145413785125,0,0,1478),
   (1,132719253875,0,0,1358),
   (1,138843863250,0,0,2632),
   (1,106800910125,0,0,891),
   (1,145951691375,0,0,1544),
   (1,152291535125,0,0,1830),
   (1,151518113250,0,0,1413),
   (1,145201316375,0,0,496),
   (1,151801722625,0,0,1680),
   (1,120532207000,0,0,3099),
   (1,145181050750,0,0,8),
   (1,152311925750,0,0,2104),
   (1,100950910750,0,0,5257),
   (1,151810676375,0,0,920),
   (1,151304035750,0,0,1328),
   (1,133216942000,0,0,2196),
   (1,114175145125,0,0,3064),
   (1,139604067000,0,0,1879),
   (1,114145488875,0,0,2888),
   (1,152322442000,0,0,2463),
   (1,152320910750,0,0,1821),
   (1,113900536375,0,0,2703),
   (1,151528270750,0,0,1619),
   (1,120248598875,0,0,1652),
   (1,145708755125,0,0,4),
   (1,126636505125,0,0,669),
   (1,152058005125,0,0,687),
   (1,151803770750,0,0,406),
   (1,151294302625,0,0,2),
   (1,151284943250,0,0,1),
   (1,151295130750,0,0,1171),
   (1,145678693875,0,0,458),
   (1,126890037625,0,0,2489),
   (1,139078350125,0,0,720),
   (1,151285350750,0,0,16),
   (1,145964725750,0,0,97),
   (1,145710007625,0,0,1306),
   (1,145690477625,0,0,2139),
   (1,143929426400,0,0,2259),
   (1,137826692025,0,0,531),
   (1,145455598275,0,0,1210),
   (1,144174754525,0,0,1254),
   (1,126361879525,0,0,18),
   (1,101450176400,0,0,4049),
   (1,145964645150,0,0,465),
   (1,145710832650,0,0,1805),
   (1,145151317650,0,0,1),
   (1,95102505150,0,0,2851),
   (1,145659942650,0,0,1),
   (1,145914270775,0,0,1),
   (1,132475162025,0,0,4),
   (1,138842755775,0,0,163),
   (1,152281443275,0,0,1),
   (1,145700662025,0,0,1686),
   (1,126850975150,0,0,1023),
   (1,139607272025,0,0,2245),
   (1,152312725775,0,0,67),
   (1,145690476400,0,0,653),
   (1,145690493900,0,0,2052),
   (1,143930223925,0,0,2329),
   (1,150796630175,0,0,2851),
   (1,126118130175,0,0,1974),
   (1,152068130175,0,0,624),
   (1,145709552050,0,0,1347),
   (1,152320130175,0,0,2029),
   (1,152068645800,0,0,2016),
   (1,126890005800,0,0,2593),
   (1,132739630800,0,0,1361),
   (1,114165833925,0,0,3275),
   (1,126108381425,0,0,2388),
   (1,132222068925,0,0,1652),
   (1,145954897050,0,0,1306),
   (1,139342772675,0,0,32),
   (1,139087710800,0,0,1159),
   (1,132730695800,0,0,653),
   (1,152292463300,0,0,1856),
   (1,132720083950,0,0,9),
   (1,120279083950,0,0,950),
   (1,151559583950,0,0,1),
   (1,145942756450,0,0,1588),
   (1,132486553325,0,0,158),
   (1,152272100825,0,0,252),
   (1,139595929575,0,0,2584),
   (1,145954977075,0,0,1101),
   (1,152016584600,0,0,2192),
   (1,133218162725,0,0,2027),
   (1,152301772100,0,0,1112),
   (1,139087694600,0,0,1671),
   (1,152322100850,0,0,1918),
   (1,152037335850,0,0,1416),
   (1,151813539600,0,0,1),
   (1,144692772750,0,0,1888),
   (1,151305679000,0,0,2016),
   (1,139078335875,0,0,2333),
   (1,152302632750,0,0,1518),
   (1,151813930875,0,0,1813),
   (1,139322492150,0,0,3446),
   (1,145710774025,0,0,2665),
   (1,145965150275,0,0,2333),
   (1,152301805925,0,0,1599),
   (1,151794009700,0,0,2124),
   (1,149748111301,0,0,3840),
   (1,150500845676,0,0,1636),
   (1,133168033176,0,0,3253),
   (1,133228189426,0,0,2008),
   (1,133157111301,0,0,2727),
   (1,152308283176,0,0,1938),
   (1,132984064426,0,0,618),
   (1,139534470676,0,0,240),
   (1,152318845676,0,0,2534),
   (1,145667298801,0,0,919),
   (1,132983314426,0,0,1050),
   (1,138841923801,0,0,1155),
   (1,132982564426,0,0,657),
   (1,152016564426,0,0,199),
   (1,133247830051,0,0,1),
   (1,114175595676,0,0,6832),
   (1,145944392551,0,0,912),
   (1,145198127551,0,0,1953),
   (1,152035236926,0,0,461),
   (1,151793830676,0,0,231),
   (1,145384471301,0,0,241),
   (1,151802830676,0,0,1),
   (1,150775502551,0,0,347),
   (1,145413799426,0,0,588),
   (1,144398580676,0,0,976),
   (1,139350549426,0,0,1),
   (1,139088065051,0,0,1),
   (1,132984190051,0,0,874),
   (1,150491112551,0,0,1605),
   (1,149779393801,0,0,2224),
   (1,144153628176,0,0,559),
   (1,152065737551,0,0,615),
   (1,151538800051,0,0,1),
   (1,145436081301,0,0,1),
   (1,151792753176,0,0,1),
   (1,133218971926,0,0,25),
   (1,145882535051,0,0,1427),
   (1,152292300676,0,0,530),
   (1,145455988176,0,0,1),
   (1,145883769426,0,0,1),
   (1,138589660051,0,0,423),
   (1,152269270051,0,0,1),
   (1,152066566926,0,0,1),
   (1,152027535676,0,0,1),
   (1,152311566926,0,0,1),
   (1,120014208176,0,0,1000),
   (1,133248192551,0,0,5),
   (1,151763051926,0,0,5),
   (1,151772833176,0,0,6),
   (1,145445505051,0,0,3),
   (1,139596723801,0,0,1),
   (1,126850943176,0,0,11),
   (1,139556036926,0,0,4),
   (1,139576755676,0,0,1),
   (1,145944380676,0,0,1),
   (1,145202131301,0,0,1),
   (1,152271693801,0,0,1),
   (1,150532616301,0,0,249),
   (1,151549428801,0,0,1),
   (1,133238101301,0,0,488),
   (1,145456523176,0,0,1),
   (1,145934633801,0,0,1),
   (1,149739143201,0,0,4067),
   (1,152249690076,0,0,1413),
   (1,114165705701,0,0,3238),
   (1,139261033826,0,0,2268),
   (1,152016502576,0,0,1322),
   (1,144163783826,0,0,706),
   (1,139342690076,0,0,2),
   (1,152311065076,0,0,442),
   (1,126637252576,0,0,1545),
   (1,145200174451,0,0,9),
   (1,126870893201,0,0,5),
   (1,151051408826,0,0,1827),
   (1,145911425076,0,0,1015),
   (1,151539550076,0,0,361),
   (1,145913784451,0,0,1),
   (1,145953643826,0,0,1),
   (1,151813831326,0,0,1),
   (1,126880268826,0,0,5),
   (1,151295550076,0,0,23),
   (1,139350503826,0,0,3),
   (1,145415363201,0,0,2),
   (1,145707956951,0,0,3),
   (1,145689222576,0,0,5),
   (1,145914238201,0,0,1),
   (1,132984581951,0,0,1),
   (1,145961066951,0,0,1323),
   (1,152241566951,0,0,1),
   (1,152302129451,0,0,1),
   (1,139576395076,0,0,1),
   (1,151996239451,0,0,27),
   (1,151773192576,0,0,5),
   (1,145659536326,0,0,1),
   (1,145190801951,0,0,1),
   (1,145201364451,0,0,1),
   (1,145963895701,0,0,1),
   (1,145688443201,0,0,1),
   (1,151020880701,0,0,1),
   (1,152261521326,0,0,1),
   (1,139342021326,0,0,1),
   (1,126606818826,0,0,693),
   (1,151275193826,0,0,1),
   (1,139566631326,0,0,1),
   (1,138589647576,0,0,1),
   (1,132740460076,0,0,1),
   (1,133239273201,0,0,1),
   (1,126891633201,0,0,1),
   (1,152312759451,0,0,2),
   (1,144417675101,0,0,25),
   (1,145950503226,0,0,561),
   (1,151557940726,0,0,1),
   (1,132720471976,0,0,1),
   (1,138081440726,0,0,2),
   (1,145954518851,0,0,1),
   (1,144937613226,0,0,2),
   (1,152056394476,0,0,1),
   (1,145190410101,0,0,1),
   (1,126881441351,0,0,1),
   (1,151783831976,0,0,1),
   (1,152280613851,0,0,1),
   (1,151793520101,0,0,1),
   (1,145171676351,0,0,1),
   (1,126881082601,0,0,1),
   (1,139554833226,0,0,3),
   (1,139351317601,0,0,1),
   (1,132964223851,0,0,1),
   (1,132485723851,0,0,1),
   (1,126383005101,0,0,1),
   (1,133238895726,0,0,1),
   (1,139536099476,0,0,1),
   (1,151020490101,0,0,1),
   (1,150786521351,0,0,1),
   (1,132984974476,0,0,1),
   (1,113911115726,0,0,900),
   (1,131977928226,0,0,491),
   (1,145435756351,0,0,5),
   (1,107808006976,0,0,313),
   (1,139088100726,0,0,1),
   (1,132232241976,0,0,1725),
   (1,145944398226,0,0,4),
   (1,152047899476,0,0,4),
   (1,138782535126,0,0,1471),
   (1,152239957001,0,0,1932),
   (1,107816910126,0,0,1695),
   (1,145689566376,0,0,5),
   (1,119984503876,0,0,112),
   (1,132719660126,0,0,1),
   (1,125863425751,0,0,894),
   (1,107817722626,0,0,517),
   (1,145151332001,0,0,1),
   (1,138823222626,0,0,1),
   (1,138590035126,0,0,5),
   (1,152068597626,0,0,652),
   (1,101439582626,0,0,3272),
   (1,144682942001,0,0,3),
   (1,139037645126,0,0,8),
   (1,152320067001,0,0,1),
   (1,132710317001,0,0,1),
   (1,126372442001,0,0,1),
   (1,151529488876,0,0,1),
   (1,152322098251,0,0,2),
   (1,133188036376,0,0,1),
   (1,139586864501,0,0,1),
   (1,152320083251,0,0,2),
   (1,151285333251,0,0,1),
   (1,152322848876,0,0,5),
   (1,152321723876,0,0,5),
   (1,139351333876,0,0,1),
   (1,133228693251,0,0,2),
   (1,144683412001,0,0,2),
   (1,152058443251,0,0,5),
   (1,145689631376,0,0,5),
   (1,145171693876,0,0,2),
   (1,126891662626,0,0,1),
   (1,144937319501,0,0,2),
   (1,151803772626,0,0,5),
   (1,152312335751,0,0,4),
   (1,152048305126,0,0,3),
   (1,100697004526,0,0,1870),
   (1,125619660776,0,0,8),
   (1,145456379526,0,0,1),
   (1,152319285776,0,0,1),
   (1,139340395151,0,0,1),
   (1,144907207651,0,0,1),
   (1,144946676401,0,0,1),
   (1,145964270151,0,0,1),
   (1,126634911401,0,0,1),
   (1,151559130151,0,0,1),
   (1,152027505151,0,0,1),
   (1,145191583276,0,0,2),
   (1,138335755151,0,0,1),
   (1,145710786401,0,0,5),
   (1,126890005776,0,0,1),
   (1,145434943276,0,0,2),
   (1,132486521401,0,0,2),
   (1,139342412026,0,0,5),
   (1,150796272026,0,0,2),
   (1,126880662651,0,0,2),
   (1,133238506401,0,0,2),
   (1,145679491401,0,0,5),
   (1,133248272651,0,0,2),
   (1,139596304526,0,0,5),
   (1,132984992651,0,0,2),
   (1,133249087651,0,0,2),
   (1,113900927051,0,0,1582),
   (1,133239208301,0,0,14),
   (1,120523598926,0,0,1),
   (1,151549005176,0,0,5),
   (1,132232239551,0,0,1160),
   (1,152311958301,0,0,5),
   (1,151275162051,0,0,1),
   (1,152017755801,0,0,5),
   (1,152292380801,0,0,5),
   (1,145456099551,0,0,5),
   (1,152036897051,0,0,5),
   (1,145709568926,0,0,5),
   (1,152027975176,0,0,5),
   (1,145709569551,0,0,5),
   (1,152272116426,0,0,5),
   (1,145953351426,0,0,4),
   (1,152047508301,0,0,4),
   (1,152312807051,0,0,6),
   (1,152068521451,0,0,1),
   (1,152067365201,0,0,5),
   (1,145708802701,0,0,5),
   (1,152302224576,0,0,4),
   (1,152066975201,0,0,5),
   (1,151304506451,0,0,5),
   (1,152312365826,0,0,3),
   (1,152281069576,0,0,5),
   (1,145456522701,0,0,3),
   (1,152047507701,0,0,4),
   (1,152058477076,0,0,5),
   (1,138832990851,0,0,1),
   (1,133208397101,0,0,2),
   (1,145436147101,0,0,5),
   (1,151030663351,0,0,2),
   (1,151051382101,0,0,2),
   (1,145425601476,0,0,5),
   (1,145954163976,0,0,3),
   (1,152047899601,0,0,3),
   (1,133247850876,0,0,2),
   (1,152056866501,0,0,4),
   (1,152301382751,0,0,3),
   (1,151783820876,0,0,4),
   (1,145710025251,0,0,6),
   (1,145953742151,0,0,3),
   (1,152048289651,0,0,5),
   (1,132740461551,0,0,2),
   (1,145964337176,0,0,6),
   (1,152322541576,0,0,2),
   (1,82121565077,0,0,763),
   (1,120198127577,0,0,4623),
   (1,107268830702,0,0,140),
   (1,138050471327,0,0,1627),
   (1,151048908827,0,0,2196),
   (1,120278596327,0,0,1830),
   (1,76028221327,0,0,8344),
   (1,139016893202,0,0,2412),
   (1,114144236952,0,0,2982),
   (1,144174315077,0,0,2153),
   (1,145669627577,0,0,1812),
   (1,114143861952,0,0,1619),
   (1,139603236952,0,0,3785),
   (1,151557143202,0,0,2229),
   (1,139352065077,0,0,3572),
   (1,131713018202,0,0,811),
   (1,150541924452,0,0,47),
   (1,138783346327,0,0,2312),
   (1,152231393202,0,0,2226),
   (1,152068111952,0,0,1590),
   (1,138579846327,0,0,1913),
   (1,132983768202,0,0,2198),
   (1,151792768202,0,0,3),
   (1,145953346327,0,0,2985),
   (1,113137596952,0,0,5510),
   (1,113147753202,0,0,2367),
   (1,107562206327,0,0,2570),
   (1,139535643827,0,0,21),
   (1,151558300077,0,0,2651),
   (1,138811831327,0,0,1334),
   (1,144398550077,0,0,2051),
   (1,120014565702,0,0,90),
   (1,107034893827,0,0,2991),
   (1,139545050077,0,0,3),
   (1,132739581327,0,0,4),
   (1,133236471952,0,0,1170),
   (1,151031003202,0,0,1311),
   (1,151040003202,0,0,1),
   (1,145678690702,0,0,24),
   (1,145943550077,0,0,1),
   (1,152292456327,0,0,1728),
   (1,131448941327,0,0,2682),
   (1,126361441327,0,0,953),
   (1,152299722577,0,0,1690),
   (1,126575910077,0,0,1984),
   (1,119750519452,0,0,1537),
   (1,145425519452,0,0,2210),
   (1,114135300702,0,0,2887),
   (1,133218503827,0,0,369),
   (1,132485316327,0,0,6),
   (1,151997441327,0,0,1894),
   (1,139351363202,0,0,992),
   (1,151305706952,0,0,2300),
   (1,132191535702,0,0,1127),
   (1,126850520077,0,0,5),
   (1,126107566952,0,0,66),
   (1,120268895077,0,0,1),
   (1,132963832577,0,0,1),
   (1,152310332577,0,0,1025),
   (1,145943957577,0,0,2972),
   (1,126586083202,0,0,2585),
   (1,145903270702,0,0,365),
   (1,131723208202,0,0,2203),
   (1,132730630077,0,0,284),
   (1,139351348827,0,0,351),
   (1,133208801952,0,0,2614),
   (1,145965098827,0,0,1487),
   (1,151802896327,0,0,2),
   (1,113667380702,0,0,66),
   (1,145709974452,0,0,3),
   (1,145180646952,0,0,1848),
   (1,152007225077,0,0,1073),
   (1,145934584452,0,0,2090),
   (1,151802147577,0,0,1908),
   (1,145699444452,0,0,76),
   (1,152311148202,0,0,1732),
   (1,152272101952,0,0,1507),
   (1,145954165702,0,0,2035),
   (1,145871971977,0,0,5331),
   (1,132464159477,0,0,1024),
   (1,138295018852,0,0,749),
   (1,145161034477,0,0,5),
   (1,125579409477,0,0,856),
   (1,126087612602,0,0,811),
   (1,120238784477,0,0,986),
   (1,139321987602,0,0,1),
   (1,132191534477,0,0,1),
   (1,144184893852,0,0,5),
   (1,144691550102,0,0,4),
   (1,133218112602,0,0,1),
   (1,126840784477,0,0,4),
   (1,126108378227,0,0,1934),
   (1,145710737602,0,0,2),
   (1,152322956352,0,0,2042),
   (1,132913785102,0,0,1897),
   (1,145414175727,0,0,146),
   (1,126616519477,0,0,5),
   (1,126361066352,0,0,76),
   (1,126850128852,0,0,5),
   (1,126636847602,0,0,1),
   (1,139291550727,0,0,1),
   (1,145923972602,0,0,1),
   (1,133198597602,0,0,2),
   (1,151813847602,0,0,1),
   (1,133167707602,0,0,5),
   (1,151556770102,0,0,2),
   (1,139331379477,0,0,2),
   (1,138832176352,0,0,2),
   (1,151040379477,0,0,1),
   (1,126118129477,0,0,5),
   (1,133207988852,0,0,1),
   (1,151295113852,0,0,3),
   (1,139332660727,0,0,1),
   (1,132484911352,0,0,1),
   (1,151264614477,0,0,2),
   (1,139097051977,0,0,2),
   (1,145964255102,0,0,1),
   (1,144672427602,0,0,3),
   (1,145710318227,0,0,8),
   (1,138579880727,0,0,1),
   (1,139088505727,0,0,6),
   (1,120532600102,0,0,1),
   (1,151305662602,0,0,9),
   (1,151803771977,0,0,2),
   (1,132984585102,0,0,7),
   (1,145200991977,0,0,2),
   (1,145689680102,0,0,15),
   (1,139352993852,0,0,9),
   (1,145169253877,0,0,2378),
   (1,107543082002,0,0,1457),
   (1,151996988252,0,0,2035),
   (1,131448957002,0,0,2938),
   (1,126615363252,0,0,1),
   (1,151548175752,0,0,3),
   (1,151781394502,0,0,843),
   (1,120279050752,0,0,974),
   (1,138588832002,0,0,4),
   (1,138823222627,0,0,1552),
   (1,132983785127,0,0,1),
   (1,151559972627,0,0,1427),
   (1,139027082627,0,0,5),
   (1,126830598252,0,0,5),
   (1,137806785752,0,0,2139),
   (1,120512645127,0,0,1),
   (1,139037660752,0,0,1),
   (1,145923598252,0,0,1),
   (1,139097442002,0,0,1),
   (1,132232238877,0,0,1883),
   (1,151813942002,0,0,7),
   (1,132944286377,0,0,619),
   (1,133236880127,0,0,40),
   (1,145710317627,0,0,4),
   (1,132993552002,0,0,1),
   (1,145883755752,0,0,1),
   (1,145883771377,0,0,2592),
   (1,144937302627,0,0,1),
   (1,151811897002,0,0,2),
   (1,126383037627,0,0,1),
   (1,126891647627,0,0,961),
   (1,94593879527,0,0,410),
   (1,132730207652,0,0,1),
   (1,151010301402,0,0,1),
   (1,120279442027,0,0,1),
   (1,133247035777,0,0,1),
   (1,133227520152,0,0,1),
   (1,132486129527,0,0,1),
   (1,145192020152,0,0,3),
   (1,145941552027,0,0,673),
   (1,152067723902,0,0,1173),
   (1,139566567652,0,0,1),
   (1,126637286402,0,0,1),
   (1,145395083902,0,0,1),
   (1,152037662027,0,0,4),
   (1,132720115152,0,0,1),
   (1,113911506402,0,0,971),
   (1,138590053277,0,0,1),
   (1,145191632027,0,0,1),
   (1,150023973927,0,0,1578),
   (1,132740380177,0,0,1085),
   (1,132485708302,0,0,1),
   (1,139087286427,0,0,1),
   (1,151304911427,0,0,1),
   (1,144439224552,0,0,676),
   (1,151040802677,0,0,1),
   (1,145201802677,0,0,1),
   (1,145933006427,0,0,1),
   (1,126881069552,0,0,1),
   (1,139301724577,0,0,1),
   (1,145170880827,0,0,1),
   (1,144937318327,0,0,1),
   (1,139341975202,0,0,1),
   (1,120279491452,0,0,1),
   (1,139057990852,0,0,1010),
   (1,151529522102,0,0,1),
   (1,139597085852,0,0,1),
   (1,139575992127,0,0,1),
   (1,137541893853,0,0,3085),
   (1,125100878228,0,0,1758),
   (1,144407909478,0,0,981),
   (1,132211425103,0,0,168),
   (1,139575878228,0,0,1),
   (1,144680971978,0,0,2372),
   (1,151732534478,0,0,5),
   (1,139321206353,0,0,5),
   (1,138548565728,0,0,1),
   (1,139525909478,0,0,5),
   (1,132730206353,0,0,1),
   (1,107309128228,0,0,843),
   (1,152261471978,0,0,1),
   (1,126616175103,0,0,5),
   (1,126118143853,0,0,1807),
   (1,145202143853,0,0,1),
   (1,152312362603,0,0,5),
   (1,100687222603,0,0,2257),
   (1,126849722603,0,0,5),
   (1,144429019478,0,0,5),
   (1,132943097603,0,0,5),
   (1,126596222603,0,0,5),
   (1,139331769478,0,0,1),
   (1,151000535103,0,0,2),
   (1,145659910103,0,0,1),
   (1,132231410103,0,0,1),
   (1,144438847603,0,0,1),
   (1,152292456978,0,0,38),
   (1,143929816978,0,0,5),
   (1,132729426353,0,0,5),
   (1,126097801353,0,0,5),
   (1,113920848228,0,0,2),
   (1,114154848228,0,0,5),
   (1,132984535728,0,0,1),
   (1,126118551353,0,0,1),
   (1,145446301353,0,0,3),
   (1,132933739478,0,0,643),
   (1,151559911353,0,0,1),
   (1,139098598853,0,0,5),
   (1,151050192603,0,0,1),
   (1,151529520728,0,0,4),
   (1,151791958853,0,0,5),
   (1,151274786978,0,0,1),
   (1,151773630728,0,0,9),
   (1,145709990103,0,0,11),
   (1,126870881353,0,0,1),
   (1,151549803228,0,0,4),
   (1,145965084478,0,0,3),
   (1,139351381978,0,0,1),
   (1,107818179478,0,0,2404),
   (1,139606913853,0,0,10),
   (1,151813930728,0,0,13),
   (1,150032535128,0,0,2254),
   (1,112904410128,0,0,1400),
   (1,126606363253,0,0,847),
   (1,150745832003,0,0,5),
   (1,144662628878,0,0,2),
   (1,113666160128,0,0,5),
   (1,145455613253,0,0,188),
   (1,145953675753,0,0,2),
   (1,145893941378,0,0,1776),
   (1,145924441378,0,0,169),
   (1,144427473253,0,0,5),
   (1,145161457628,0,0,2),
   (1,113647020128,0,0,5),
   (1,151519285753,0,0,1),
   (1,126127895128,0,0,1),
   (1,107817363878,0,0,2351),
   (1,138843160753,0,0,1),
   (1,152271707628,0,0,3),
   (1,152035302003,0,0,1),
   (1,126870848878,0,0,1),
   (1,139556020753,0,0,1),
   (1,145913848878,0,0,1),
   (1,133249489503,0,0,1),
   (1,145425552628,0,0,1),
   (1,145649802628,0,0,1),
   (1,152260725128,0,0,1),
   (1,151294740753,0,0,1),
   (1,144937725753,0,0,1),
   (1,137318488903,0,0,1269),
   (1,126372004528,0,0,1),
   (1,100951317028,0,0,2098),
   (1,145434520153,0,0,1),
   (1,151986879528,0,0,1),
   (1,145943129528,0,0,1),
   (1,145708770153,0,0,1),
   (1,144439270153,0,0,1),
   (1,152311973278,0,0,3),
   (1,113920848903,0,0,1),
   (1,151743130153,0,0,1),
   (1,151557598903,0,0,1),
   (1,138824036403,0,0,1),
   (1,145190396403,0,0,1),
   (1,145181037028,0,0,1),
   (1,145201380778,0,0,1),
   (1,126616600153,0,0,1),
   (1,151763475778,0,0,1),
   (1,151234520803,0,0,1281),
   (1,120502880178,0,0,1),
   (1,145424380178,0,0,1),
   (1,139057598928,0,0,1),
   (1,126890427053,0,0,1),
   (1,113657193303,0,0,1),
   (1,144692365178,0,0,1),
   (1,126890818303,0,0,1),
   (1,138579865803,0,0,1),
   (1,145415428928,0,0,1),
   (1,126850162078,0,0,1),
   (1,126881412078,0,0,1),
   (1,151050193328,0,0,1),
   (1,144184943953,0,0,1),
   (1,139605287703,0,0,1),
   (1,139352570828,0,0,1),
   (1,139556443978,0,0,1),
   (1,145426007103,0,0,1),
   (1,132740460253,0,0,1),
   (1,94593082004,0,0,5),
   (1,132943082004,0,0,1278),
   (1,132455582004,0,0,1792),
   (1,151294644504,0,0,2434),
   (1,144935285129,0,0,19),
   (1,132992707004,0,0,57),
   (1,150990378879,0,0,2179),
   (1,145893503879,0,0,2540),
   (1,107816957004,0,0,2529),
   (1,126637269504,0,0,3176),
   (1,151773613254,0,0,7),
   (1,139606832004,0,0,2777),
   (1,139596722629,0,0,2450),
   (1,100941535754,0,0,3071),
   (1,126127863879,0,0,16),
   (1,94847801379,0,0,1729),
   (1,145414988879,0,0,1),
   (1,126596254504,0,0,1),
   (1,145933363879,0,0,1),
   (1,152290801379,0,0,1),
   (1,151773254504,0,0,2),
   (1,145964738879,0,0,2),
   (1,131967723879,0,0,1891),
   (1,125365786379,0,0,2537),
   (1,132974380129,0,0,1),
   (1,151529083254,0,0,1),
   (1,144945865129,0,0,742),
   (1,152066958879,0,0,1),
   (1,113921677629,0,0,1175),
   (1,139067772004,0,0,1),
   (1,152200910779,0,0,4011),
   (1,126342317029,0,0,69),
   (1,151294660779,0,0,1),
   (1,107309129529,0,0,995),
   (1,139566160779,0,0,1),
   (1,138579067029,0,0,1),
   (1,132231426404,0,0,1),
   (1,151792379529,0,0,3),
   (1,151773660779,0,0,8),
   (1,120023583279,0,0,1854),
   (1,152320067654,0,0,1445),
   (1,133208364529,0,0,1),
   (1,120513067654,0,0,1),
   (1,132445865154,0,0,1),
   (1,151529068279,0,0,1),
   (1,144937287029,0,0,1),
   (1,126626350154,0,0,1),
   (1,125365380179,0,0,2204),
   (1,145659130179,0,0,479),
   (1,114145083304,0,0,1669),
   (1,144947427054,0,0,1),
   (1,144936911429,0,0,1),
   (1,133188443304,0,0,1),
   (1,132700177679,0,0,1851),
   (1,145171693304,0,0,1),
   (1,120513490804,0,0,2755),
   (1,114145474579,0,0,1),
   (1,131723615204,0,0,1795),
   (1,132232240204,0,0,1),
   (1,145405663329,0,0,1),
   (1,145181428354,0,0,1),
   (1,144927553979,0,0,1),
   (1,126890835879,0,0,628),
   (1,151741926405,0,0,1),
   (1,145941926405,0,0,1),
   (1,139605988905,0,0,1),
   (1,152270067030,0,0,1),
   (1,151783738905,0,0,1),
   (1,114165395155,0,0,1),
   (1,132231817030,0,0,1),
   (1,151529488905,0,0,1),
   (1,152058426405,0,0,4),
   (1,137826708280,0,0,1),
   (1,145446239530,0,0,1),
   (1,139575552030,0,0,1),
   (1,152026739530,0,0,1),
   (1,107563052655,0,0,1),
   (1,145708755780,0,0,1),
   (1,145181818280,0,0,1),
   (1,145708381405,0,0,1),
   (1,138548973930,0,0,1),
   (1,139068114555,0,0,13),
   (1,151762661430,0,0,1),
   (1,144184942680,0,0,1),
   (1,94848208930,0,0,2274),
   (1,152309927680,0,0,1),
   (1,132994318305,0,0,1),
   (1,151304475180,0,0,1),
   (1,139301333955,0,0,1),
   (1,152017740205,0,0,1),
   (1,139331443330,0,0,1),
   (1,145171678330,0,0,1),
   (1,144683381480,0,0,246),
   (1,132964663355,0,0,1),
   (1,126627180255,0,0,1094),
   (1,132982567681,0,0,3174),
   (1,152016942681,0,0,240),
   (1,95102505181,0,0,2658),
   (1,120024395806,0,0,2595),
   (1,126871317681,0,0,77),
   (1,151557974556,0,0,1),
   (1,138843162056,0,0,1),
   (1,138569725181,0,0,1),
   (1,113158755831,0,0,3461),
   (1,120513443331,0,0,1),
   (1,152036521456,0,0,1),
   (1,152261131456,0,0,1),
   (1,145893537731,0,0,1876),
   (1,144184960231,0,0,1),
   (1,126881054006,0,0,22),
   (1,133249087831,0,0,2131),
   (1,145698599582,0,0,1),
   (1,144692771457,0,0,1),
   (1,138569725207,0,0,1),
   (1,126871320832,0,0,2179),
   (1,145952537732,0,0,1),
   (1,133249087107,0,0,1564),
   (1,152261945282,0,0,1),
   (1,120269318983,0,0,1673),
   (1,126891616483,0,0,1298),
   (1,120523257758,0,0,1614),
   (1,144184960259,0,0,2165),
   (1,132964664034,0,0,1581),
   (1,133249445910,0,0,2265),
   (2,139338345675,145649787701,120279490180,1),
   (2,139575095675,145443911976,120025208305,1),
   (2,145931783175,132984175751,126128302054,1),
   (2,139585330050,145189598876,126128707654,299),
   (2,145901658800,133237661951,120279100805,1),
   (2,145943096300,132738832651,126128318253,1),
   (2,139097424425,145425927026,132456035753,1),
   (2,145960643800,126636538826,120023989554,1),
   (2,132475534425,145893928301,126891144478,1),
   (2,126626753175,138070865076,145700129529,25265),
   (2,139067300675,144662662076,133238893853,3705),
   (2,113921613175,139352550076,145629458929,1),
   (2,120512269425,145953736951,132456005180,10668),
   (2,133239269425,101439989551,145943128228,1),
   (2,120521629425,125874395776,145963862603,4016),
   (2,145710316925,137827050076,120279474579,2),
   (2,139605614425,144652440726,120523257053,4189),
   (2,138324771300,145444270151,132984581353,230),
   (2,126881458800,144897035101,139556379503,7839),
   (2,132984976300,125873598251,145931378853,1),
   (2,132444627575,145953693176,120513490805,1),
   (2,138569627575,133249473801,144164615180,1),
   (2,145922768200,132993505126,126128693902,1),
   (2,126361471325,132974819426,145932551405,1),
   (2,139322033825,132984519426,144907208305,10027),
   (2,139007128200,145709178176,114175600804,1),
   (2,145669628200,139352942551,107543521429,7175),
   (2,138040753200,145709975676,120523238904,1),
   (2,107553659450,145456506301,139545442029,3551),
   (2,133208393825,145943113801,114174380154,4131),
   (2,126352456950,145933819426,132972802004,1),
   (2,145688800700,139320456301,120269335179,18744),
   (2,120248597575,144926708301,139606081352,2),
   (2,133238488200,120278302001,145892723227,1),
   (2,132699363825,145952910051,120279489504,2260),
   (2,139322426325,144947083801,132934113254,3006),
   (2,138833348825,126879863901,145659925102,1),
   (2,139301333825,145679003176,120523630179,8550),
   (2,126891661950,139545816301,144174380129,8854),
   (2,143420800100,139607255676,114175990828,1),
   (2,145444628225,120279084576,139555613827,7169),
   (2,139584878225,145395083826,120279520777,3),
   (2,145932940725,132964647551,126381004528,5945),
   (2,145445456350,132984176926,138315004528,24),
   (2,138833393850,145433738901,132964630077,4589),
   (2,126634878850,139595893801,144429083953,1087),
   (2,137572785100,120523662676,145709909452,1),
   (2,145932566350,133197784426,120279506428,9945),
   (2,139585722600,126381770126,145171255702,2070),
   (2,107807551350,139352972551,145639224503,19511),
   (2,145688816975,120258755126,139322441327,1),
   (2,138843160725,133207550751,145181411952,10203),
   (2,145453676975,139566206301,114165379528,6901),
   (2,132475161975,120523253826,145952082627,5300),
   (2,145709974475,101195862551,139097785778,2),
   (2,139342788850,145120815676,132232208278,1),
   (2,120512628875,145709926301,138325568228,102),
   (2,145952503875,114175566976,132963817577,5),
   (2,126879426375,145933363176,132231833853,1950),
   (2,145963442000,120532175676,125874395728,7339),
   (2,145943114500,133188002576,114175975152,1),
   (2,138080630750,132973567026,145446299452,1),
   (2,138823225125,126362644426,145699738853,12),
   (2,145628645150,139352955701,107817756377,1),
   (2,138579426400,126890425101,145668521327,1),
   (2,132964598275,145424784476,138843130077,2232),
   (2,126616973275,144408348826,139596690727,179),
   (2,126381786400,113656801351,145964675077,23173),
   (2,145962302025,113921659426,126879051353,16735),
   (2,145436115150,139546158176,120512661430,1),
   (2,133238898900,144682173801,139037238879,49475),
   (2,125874395800,120531394476,145963471952,4),
   (2,139576365175,126626300751,145160705702,22362),
   (2,132954458950,126636893176,145913003878,1)]
-- END GENERATED CHUNK

set_option maxRecDepth 1000000 in
theorem storedOKProbeChunk_ok :
    (storedOKProbeChunk.all packedRowOKB) = true := by decide +kernel

theorem storedOKProbeChunk_storedOK :
    ∀ s ∈ storedOKProbeChunk.map decodePackedRow, StoredOK s :=
  storedOK_chunk storedOKProbeChunk_ok

/-- Partial RHS contribution of a packed row (pair `w`, matching
`2w`, shift `0`), matching `Rhs` of the translate. -/
def packedRowRhs (p : PackedRow) : Nat :=
  match p with
  | (1, _, _, _, w) => w
  | (2, _, _, _, w) => 2 * w
  | _ => 0

/-- Sparse touches of a packed row (support size with multiplicity). -/
def packedRowTouches (p : PackedRow) : Nat :=
  match p with
  | (2, _, _, _, _) => 3
  | (0, _, _, _, _) => 2
  | (1, _, _, _, _) => 2
  | _ => 0

set_option maxRecDepth 1000000 in
theorem storedOKProbeChunk_census :
    storedOKProbeChunk.length = 3000
      ∧ (storedOKProbeChunk.map packedRowRhs).sum = 1559302
      ∧ (storedOKProbeChunk.map packedRowTouches).sum = 6074 := by
  decide +kernel

/-- Falsifier controls: bad kind, zero weight, and the threshold-`β`
pair row (`ctrlC` packed) are all rejected; mutating the chunk
head's weight to 0 rejects the whole chunk. -/
theorem ctrl_packed_bad_kind : packedRowOKB (3, 0, 0, 0, 1) = false := by
  decide

theorem ctrl_packed_zero_weight :
    packedRowOKB (1, 88479783800, 0, 0, 0) = false := by decide

theorem ctrl_packed_pair_threshold_rejected :
    packedRowOKB (1, 88479783800, 0, 0, 1) = false := by decide

set_option maxRecDepth 1000000 in
theorem ctrl_packed_chunk_mutated_rejected :
    ((0, 56691063775, 56446923150, 0, 0)
      :: storedOKProbeChunk.tail).all packedRowOKB = false := by
  decide +kernel

/-- Chunk-count arithmetic for the full discharge at probe chunk
size: 639 chunks of 3,000 cover 1,915,570 rows. -/
theorem ctrl_storedok_chunk_count :
    638 * 3000 + 1570 = 1915570 ∧ 1570 < 3000 := by decide

#print axioms storedOKProbeChunk_ok
#print axioms storedOKProbeChunk_census
#print axioms ctrl_packed_chunk_mutated_rejected

/-! ### Single-Nat row packing probe (parse-cost falsifier test)

Named next flip after the chunk probe: pack each `PackedRow` into
one `Nat` literal (Kleitman #207 style) to cut parse/elab cost.
Encoding is mixed-radix `kind + 3*(e1 + E*(e2 + E*(e3 + E*w)))`
with `E = 25^8` (every packed edge `< E`).  Roundtrip needs
`kind < 3` and edges `< E`; without those bounds the encoding is
not injective (controls below).  The probe chunk is generated by
`map encodePackedRow` rather than a second literal, so this
measures kernel decode overhead; literal text size is measured
exactly by `pack_single_nat_probe.py`. -/

/-- Packed-edge radix: every base-25 packed edge is `< 25^8`. -/
def edgeRadix : Nat := 152587890625

theorem edgeRadix_eq : edgeRadix = 25 ^ 8 := by decide

/-- Mixed-radix single-Nat encoding of a packed row. -/
def encodePackedRow (p : PackedRow) : Nat :=
  p.1 + 3 * (p.2.1 + edgeRadix * (p.2.2.1
    + edgeRadix * (p.2.2.2.1 + edgeRadix * p.2.2.2.2)))

/-- Inverse mixed-radix decoding. -/
def decodeSingleNat (n : Nat) : PackedRow :=
  (n % 3, n / 3 % edgeRadix, n / 3 / edgeRadix % edgeRadix,
   n / 3 / edgeRadix / edgeRadix % edgeRadix,
   n / 3 / edgeRadix / edgeRadix / edgeRadix)

/-- Roundtrip under the exact bounds the certificate rows satisfy. -/
theorem decodeSingleNat_encodePackedRow {p : PackedRow}
    (hk : p.1 < 3) (h1 : p.2.1 < edgeRadix)
    (h2 : p.2.2.1 < edgeRadix) (h3 : p.2.2.2.1 < edgeRadix) :
    decodeSingleNat (encodePackedRow p) = p := by
  obtain ⟨k, a, b, c, w⟩ := p
  have hE : 0 < edgeRadix := by decide
  have step : ∀ x t : Nat, x < edgeRadix →
      (x + edgeRadix * t) % edgeRadix = x
      ∧ (x + edgeRadix * t) / edgeRadix = t := by
    intro x t hx
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · rw [Nat.add_mul_div_left _ _ hE, Nat.div_eq_of_lt hx,
        Nat.zero_add]
  simp only [encodePackedRow, decodeSingleNat]
  have hm : (k + 3 * (a + edgeRadix
        * (b + edgeRadix * (c + edgeRadix * w)))) / 3
      = a + edgeRadix * (b + edgeRadix * (c + edgeRadix * w)) := by
    omega
  have hk' : (k + 3 * (a + edgeRadix
        * (b + edgeRadix * (c + edgeRadix * w)))) % 3 = k := by omega
  rw [hk', hm, (step a _ h1).1, (step a _ h1).2, (step b _ h2).1,
    (step b _ h2).2, (step c _ h3).1, (step c _ h3).2]

/-- Boolean check on a single-Nat row. -/
def singleNatRowOKB (n : Nat) : Bool :=
  packedRowOKB (decodeSingleNat n)

/-- Soundness: a passing single-Nat row decodes to `StoredOK`. -/
theorem storedOK_of_singleNatRowOKB {n : Nat}
    (h : singleNatRowOKB n = true) :
    StoredOK (decodePackedRow (decodeSingleNat n)) :=
  storedOK_of_packedRowOKB h

/-- Chunk form for single-Nat rows. -/
theorem storedOK_singleNat_chunk {chunk : List Nat}
    (h : (chunk.all singleNatRowOKB) = true) :
    ∀ s ∈ (chunk.map decodeSingleNat).map decodePackedRow,
      StoredOK s :=
  storedOK_chunk (by simpa [singleNatRowOKB, List.all_map] using h)

/-- Falsifier: encoding is not injective without `kind < 3`
(kind 3 wraps to kind 0 with `e1` incremented). -/
theorem ctrl_encode_kind_wrap :
    encodePackedRow (3, 0, 0, 0, 1)
      = encodePackedRow (0, 1, 0, 0, 1) := by decide

/-- Falsifier: encoding is not injective without edges `< E`. -/
theorem ctrl_encode_edge_wrap :
    encodePackedRow (0, edgeRadix, 0, 0, 1)
      = encodePackedRow (0, 0, 1, 0, 1) := by
  decide

/-- Boundary control: maximal in-bounds fields roundtrip. -/
theorem ctrl_single_roundtrip_max :
    decodeSingleNat (encodePackedRow
      (2, edgeRadix - 1, edgeRadix - 1, edgeRadix - 1, 282182))
      = (2, edgeRadix - 1, edgeRadix - 1, edgeRadix - 1, 282182) := by
  decide

/-- Falsifier: zero-weight single-Nat row rejected. -/
theorem ctrl_single_zero_weight_rejected :
    singleNatRowOKB (encodePackedRow (1, 88479783800, 0, 0, 0))
      = false := by decide

/-- The probe chunk in single-Nat form (generated, not a literal). -/
def storedOKProbeChunkSingle : List Nat :=
  storedOKProbeChunk.map encodePackedRow

set_option maxRecDepth 1000000 in
theorem storedOKProbeChunkSingle_ok :
    (storedOKProbeChunkSingle.all singleNatRowOKB) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem storedOKProbeChunkSingle_census :
    storedOKProbeChunkSingle.length = 3000
      ∧ ((storedOKProbeChunkSingle.map decodeSingleNat).map
          packedRowRhs).sum = 1559302
      ∧ ((storedOKProbeChunkSingle.map decodeSingleNat).map
          packedRowTouches).sum = 6074 := by
  decide +kernel

-- Falsifier: mutating the head single-Nat row to its zero-weight
-- encoding rejects the whole chunk.
set_option maxRecDepth 1000000 in
theorem ctrl_single_chunk_mutated_rejected :
    (encodePackedRow (0, 56691063775, 56446923150, 0, 0)
      :: storedOKProbeChunkSingle.tail).all singleNatRowOKB
      = false := by
  decide +kernel

#print axioms decodeSingleNat_encodePackedRow
#print axioms storedOK_of_singleNatRowOKB
#print axioms storedOK_singleNat_chunk
#print axioms storedOKProbeChunkSingle_ok
#print axioms storedOKProbeChunkSingle_census
#print axioms ctrl_single_chunk_mutated_rejected

end ProofAtlas500.MatchingR8Verifier
