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
end ProofAtlas500.MatchingR8Verifier
