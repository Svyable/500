/-
  Rota basis, rank six, characteristic five: exact arithmetic core
  (core-only Lean, no Mathlib).

  What is proved here, and only this:
  * the Onn coefficient c₆ = 199065600 = 2^15 * 3^5 * 5^2, hence it
    vanishes modulo 2, 3 and 5 and is nonzero modulo every prime
    7 ≤ p ≤ 47 checked explicitly (the full prime-divisor list
    {2,3,5} is the factorization plus Euclid's lemma, audited by the
    exact checker; it is not reproved from first principles here);
  * the marked-identity coefficient table t_P (signed Latin-square
    counts with prescribed diagonal equality pattern P, computed by
    the exact enumerator `tpat.c` and replayed by `check_char5.py`):
    its values modulo 5, the assignment counts, and the consistency
    identity sum_P (assignments of pattern P) * t_P = c₆, i.e.
    F(I,I,I,I,I) = c₆ ≡ 0 (mod 5);
  * the abstract bridge: a nonzero signed/weighted sum over placements
    of products of column determinants forces one placement all of
    whose column determinants are nonzero.  This is stated over ℤ for
    an abstract placement list and abstract determinant values; the
    identification of the marked polynomial P_a with such a sum, and
    P_a = (∏ det Aᵢ) * F(Q₁, …, Q₅) for the marked contraction F
    (trace formula in README.md), is written mathematics there, not
    formalized here.  No bridge is faked.  The table below is the
    diagonal restriction of F, equivalently P_a at the identity tuple.

  NOT proved here: Rota's conjecture in dimension 6 in characteristic
  2, 3 or 5, for vector spaces or arbitrary matroids.  README.md shows
  the two-mark identity closes characteristic 5 unless every pair of
  bases is mutually unbiased; that residual case is open here.
-/

namespace RotaChar5

/-- The Onn signed Latin-square coefficient in dimension six. -/
def c6 : Nat := 199065600

theorem c6_factorization : c6 = 2 ^ 15 * 3 ^ 5 * 5 ^ 2 := by decide

/-- The standard polynomial method is silent exactly where this
    coefficient vanishes: modulo 2, 3 and 5. -/
theorem c6_vanishes_mod_2_3_5 :
    c6 % 2 = 0 ∧ c6 % 3 = 0 ∧ c6 % 5 = 0 := by decide

/-- Nonvanishing at the next primes (explicit finite check; the
    general statement "char ∉ {2,3,5} ⇒ c₆ ≠ 0 in the field" follows
    from the factorization and Euclid's lemma). -/
theorem c6_nonzero_mod_small_primes :
    c6 % 7 ≠ 0 ∧ c6 % 11 ≠ 0 ∧ c6 % 13 ≠ 0 ∧ c6 % 17 ≠ 0 ∧
    c6 % 19 ≠ 0 ∧ c6 % 23 ≠ 0 ∧ c6 % 29 ≠ 0 ∧ c6 % 31 ≠ 0 ∧
    c6 % 37 ≠ 0 ∧ c6 % 41 ≠ 0 ∧ c6 % 43 ≠ 0 ∧ c6 % 47 ≠ 0 := by decide

/-- Any divisor of c₆ divides the factored form (the input to the
    prime-divisor characterization). -/
theorem dvd_c6_iff (p : Nat) : p ∣ c6 ↔ p ∣ 2 ^ 15 * 3 ^ 5 * 5 ^ 2 := by
  rw [c6_factorization]

/-- c₆ / 6 ≡ 0 (mod 5): the linear term in the expansion of the marked
    contraction F around the identity vanishes in characteristic 5. -/
theorem c6_div_six_vanishes_mod_5 : (c6 / 6) % 5 = 0 := by decide

/-! ## Marked-identity coefficient table

Patterns of the equality relation on the five diagonal marks
(a₁,…,a₅), in the order
  5, 4+1, 3+2, 3+1+1, 2+2+1, 2+1+1+1, 1+1+1+1+1.
`tPattern P` is the signed count of Latin squares of order 6 whose
first five diagonal entries have equality pattern P (representative
diagonal fixed; symbol permutations preserve the sign in even order,
so the count depends only on the pattern).  Values are computed by
exact enumeration (`tpat.c`, replayed in `check_char5.py`). -/

def tPattern : List Int :=
  [276480, 55296, 36864, 32256, 24576, 23040, 16896]

/-- Number of mark tuples (a₁,…,a₅) ∈ [6]⁵ of each pattern. -/
def patternAssignments : List Nat :=
  [6, 150, 300, 1200, 1800, 3600, 720]

theorem pattern_assignments_total :
    patternAssignments.sum = 6 ^ 5 := by decide

/-- Consistency: summing the marked coefficients over all mark tuples
    recovers the unmarked Onn coefficient.  In particular
    F(I,I,I,I,I) = c₆, which is 0 modulo 5: the unmarked identity
    carries no information in characteristic 5. -/
theorem marked_table_sums_to_c6 :
    ((List.zip patternAssignments tPattern).map
        (fun q => (q.1 : Int) * q.2)).sum = (c6 : Int) := by decide

/-- The marked coefficients modulo 5.  Five of the seven patterns are
    nonzero mod 5, so the marked contraction F is not identically zero in
    characteristic 5 (contrast the unmarked coefficient).  The two
    vanishing patterns are 5 (all marks equal) and 2+1+1+1. -/
theorem tPattern_mod_5 :
    tPattern.map (fun t => t % 5) = [0, 1, 4, 1, 1, 0, 1] := by decide

/-- All-six-marks table (patterns of (a₁,…,a₆)), same conventions.
    Order: 6, 5+1, 4+2, 4+1+1, 3+3, 3+2+1, 3+1+1+1, 2+2+2,
    2+2+1+1, 2+1+1+1+1, 1+1+1+1+1+1.  Note 5+1 is impossible for a
    Latin diagonal, hence the zero. -/
def uPattern : List Int :=
  [276480, 0, 18432, 9216, 9216, 2304, 6144, 9216, 3584, 3072, 1536]

def uPatternAssignments : List Nat :=
  [6, 180, 450, 1800, 300, 7200, 7200, 1800, 16200, 10800, 720]

theorem uPattern_assignments_total :
    uPatternAssignments.sum = 6 ^ 6 := by decide

theorem uPattern_table_sums_to_c6 :
    ((List.zip uPatternAssignments uPattern).map
        (fun q => (q.1 : Int) * q.2)).sum = (c6 : Int) := by decide

theorem uPattern_mod_5 :
    uPattern.map (fun t => t % 5) = [0, 0, 2, 1, 1, 4, 4, 1, 4, 2, 1] := by
  decide

/-! ## Abstract bridge: nonzero placement sum ⇒ transversal placement

Stated for an abstract finite list of placements and abstract integer
column-determinant values.  Instantiating `detValue` with actual
column determinants over a field of characteristic 5 (via any lift /
the same proof over that field) is the written step in README.md;
the combinatorial content — a nonzero sum has a nonzero term, and a
nonzero product has all factors nonzero — is proved here. -/

theorem exists_term_ne_zero_of_sum_ne_zero {α : Type}
    (l : List α) (f : α → Int) (h : (l.map f).sum ≠ 0) :
    ∃ a ∈ l, f a ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      by_cases ha : f a = 0
      · have h' : (l.map f).sum ≠ 0 := by
          intro hsum
          apply h
          simp [List.map_cons, List.sum_cons, ha, hsum]
        obtain ⟨b, hb, hfb⟩ := ih h'
        exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩
      · exact ⟨a, List.mem_cons_self, ha⟩

theorem prod_ne_zero_all_ne_zero (l : List Int) (h : l.prod ≠ 0) :
    ∀ x ∈ l, x ≠ 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
      intro x hx
      rw [List.prod_cons] at h
      have ha : a ≠ 0 := fun ha0 => h (by rw [ha0]; simp)
      have hl : l.prod ≠ 0 := fun hl0 => h (by rw [hl0]; simp)
      cases List.mem_cons.mp hx with
      | inl hxa => rw [hxa]; exact ha
      | inr hxl => exact ih hl x hxl

/-- The bridge in placement form.  `placements` is any finite list of
    placements, `weight` any integer weight/sign per placement, and
    `detValue σ c` the determinant of column `c` of placement `σ`
    (abstractly).  If the weighted signed sum of products of column
    determinants is nonzero, some placement has every column
    determinant nonzero — a transversal decomposition.  The converse
    is false in general, and no converse is claimed. -/
theorem transversal_of_placement_sum_ne_zero {σ : Type}
    (placements : List σ) (columns : List Nat)
    (weight : σ → Int) (detValue : σ → Nat → Int)
    (h : (placements.map
      (fun s => weight s * (columns.map (detValue s)).prod)).sum ≠ 0) :
    ∃ s ∈ placements, ∀ c ∈ columns, detValue s c ≠ 0 := by
  obtain ⟨s, hs, hterm⟩ :=
    exists_term_ne_zero_of_sum_ne_zero placements _ h
  refine ⟨s, hs, ?_⟩
  have hprod : (columns.map (detValue s)).prod ≠ 0 := by
    intro hp
    apply hterm
    rw [hp]; simp
  intro c hc
  exact prod_ne_zero_all_ne_zero _ hprod _ (List.mem_map_of_mem hc)

/-- Boundary control: the bridge hypothesis cannot be dropped.  With
    all weights zero the sum vanishes and no conclusion is available;
    this is the characteristic-5 unmarked situation in miniature
    (coefficient c₆ ≡ 0), not a counterexample to Rota. -/
theorem zero_weight_sum_vanishes {σ : Type}
    (placements : List σ) (columns : List Nat)
    (detValue : σ → Nat → Int) :
    (placements.map
      (fun s => (0 : Int) * (columns.map (detValue s)).prod)).sum = 0 := by
  induction placements with
  | nil => rfl
  | cons s l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp

end RotaChar5
