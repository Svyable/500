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

What is NOT proved here (the exact wall to a Lean-unconditional
`f(25;8,3) = 591261`): existence of a shifted maximizer (compression
iteration), construction of concrete `E`/`All` lists satisfying the
completeness hypotheses above (equivalently enumerating the 961,400
non-threshold edges), support `β(c) ∈ E` for the pair rows actually
used (non-thresholdness of those `β(c)`), and import + kernel
evaluation of the 1,915,570 certificate rows giving
`B = 1210903022 < 2048 * 591262`.  Those numeric/combinatorial inputs
remain computational + written; every implication from them is Lean.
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
end ProofAtlas500.MatchingR8Verifier
