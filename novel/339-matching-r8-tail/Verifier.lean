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

What is NOT proved here (the exact wall to a Lean-unconditional
`f(25;8,3) = 591261`): existence of a shifted maximizer (compression
iteration), non-thresholdness of the `β(c)` for pair rows actually
used, and import + kernel evaluation of the 1,915,570 certificate
rows over the concrete `eEdges` giving
`B = 1210903022 < 2048 * 591262`.  Those inputs remain computational
+ written; every implication from them is Lean.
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
end ProofAtlas500.MatchingR8Verifier
