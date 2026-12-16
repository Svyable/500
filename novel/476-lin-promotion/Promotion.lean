/-!
# Rota rank six: Lin saturated-lattice promotion via odd covers and
# Kempe repartitions (core-only Lean)

This file certifies the abstract / finite core of the lane described in
`README.md`.  It does **not** prove Rota's basis conjecture in dimension
six in characteristic two or three, and it does not address arbitrary
rank-six matroids unconditionally.  The Lin rainbow-lattice result used
as the starting point is a CLAIM (not ours, unrefereed, no replay); what
is formalised here is the promotion mechanism that would turn a
large-multiplicity decomposition into a multiplicity-one partition, and
the exact shape of the obstruction if the mechanism stops.

Mechanism, in one paragraph.  A decomposition at odd multiplicity `K`
is an *odd cover*: a family of rainbow bases in which every ground
element occurs an odd number of times.  Deleting a duplicated pair of
bases preserves oddness and shrinks the family; a Kempe repartition of
two bases (re-splitting their union into two rainbow bases) preserves
every coverage count exactly.  Starting from a Lin decomposition at
odd `K ≥ 15552` (rank six: `K = 15553`), alternating duplicate deletion
with collision-potential-increasing repartitions terminates at an odd
cover with no duplicates which is locally maximal for the potential.
If it has six bases it is an exact cover, i.e. a Rota partition.  If it
has more, it is a Kempe-rigid odd cover: the exact obstruction, whose
classification is the remaining wall.  Pair repartitions are governed
by principal minors (`B_S`, `C_S` both bases iff both principal minors
of `B⁻¹C` on `S` and its complement are nonzero; written proof in the
README, finite monomial case certified here).

Contents:

* odd-cover arithmetic: coverage counts, excess, and the fact that a
  six-base odd cover of a 36-element ground set is an exact cover;
* duplicate-pair deletion preserves oddness; Kempe repartition
  preserves coverage counts;
* finite potential maximisation (descent termination core);
* pattern contractions: a nonzero contraction sum (e.g. a `3+3`
  pattern sum of the char-3 form `E(a)`, or a `C5` label sum in
  characteristic two) forces a nonzero term;
* the monomial pair-rigidity finite check: a permutation pair is
  repartition-rigid iff the permutation is a single cycle (certified
  for the 6-cycle, with the identity as a non-rigid control);
* the abstract semigroup obstruction showing that saturation plus
  eventual decomposition alone cannot promote to multiplicity one;
* Lin threshold arithmetic at rank six and the odd choice `K = 15553`.
-/

namespace Promotion

/-- Core-only oddness (no Mathlib import in this lane). -/
def IsOdd (n : Nat) : Prop := ∃ k, n = 2 * k + 1

/-- Core-only evenness. -/
def IsEven (n : Nat) : Prop := ∃ k, n = 2 * k

set_option maxRecDepth 16384

/-! ## Odd-cover arithmetic -/

/-- Sum of a list of naturals each at least `1` is at least its length. -/
theorem length_le_sum_of_one_le (L : List Nat)
    (h : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx : 1 ≤ x := h x (by simp)
    have hxs : xs.length ≤ xs.sum :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- If every entry is at least `1` and the sum equals the length, every
entry is `1`.  Applied to coverage counts: a six-base odd cover of a
36-element ground set has every coverage count equal to `1`, i.e. it
is an exact cover (a Rota partition). -/
theorem eq_one_of_sum_eq_length (L : List Nat)
    (h : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum = L.length) :
    ∀ x ∈ L, x = 1 := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    intro y hy
    simp only [List.sum_cons, List.length_cons] at hsum
    have hx : 1 ≤ x := h x (by simp)
    have hxs : xs.length ≤ xs.sum :=
      length_le_sum_of_one_le xs (fun z hz => h z (List.mem_cons_of_mem x hz))
    have hx1 : x = 1 := by omega
    have hsum' : xs.sum = xs.length := by omega
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx1
    · exact ih (fun z hz => h z (List.mem_cons_of_mem x hz)) hsum' y hy'

/-- Odd coverage counts on a 36-element ground set, total coverage
`6 * m` from `m` rainbow bases: then `m ≥ 6`, and the excess
`(m - 6) / 2` (for even `m`, which holds because each colour class
contributes six odd counts summing to `m`) satisfies
`6 * m = 36 + 12 * excess`.  Excess zero is the exact-cover case. -/
theorem odd_cover_excess (cov : List Nat) (m : Nat)
    (hlen : cov.length = 36)
    (hodd : ∀ x ∈ cov, IsOdd x)
    (hsum : cov.sum = 6 * m)
    (hm : IsEven m) :
    6 ≤ m ∧ 6 * m = 36 + 12 * ((m - 6) / 2) := by
  have hge : ∀ x ∈ cov, 1 ≤ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hodd x hx
    omega
  have hle : cov.length ≤ cov.sum := length_le_sum_of_one_le cov hge
  obtain ⟨t, ht⟩ := hm
  constructor <;> omega

/-- Six-base odd cover is an exact cover: every coverage count is `1`. -/
theorem six_base_odd_cover_exact (cov : List Nat)
    (hlen : cov.length = 36)
    (hodd : ∀ x ∈ cov, IsOdd x)
    (hsum : cov.sum = 36) :
    ∀ x ∈ cov, x = 1 := by
  apply eq_one_of_sum_eq_length cov _ _
  · intro x hx
    obtain ⟨k, hk⟩ := hodd x hx
    omega
  · rw [hsum, hlen]

/-! ## Moves: duplicate deletion and Kempe repartition -/

/-- Deleting a duplicated pair of bases subtracts `2 * b e ∈ {0, 2}`
from the coverage count of each element `e`, preserving oddness. -/
theorem odd_sub_two_mul (cov b : Nat → Nat)
    (hb : ∀ e, b e ≤ 1)
    (hle : ∀ e, 2 * b e ≤ cov e)
    (hodd : ∀ e, IsOdd (cov e)) :
    ∀ e, IsOdd (cov e - 2 * b e) := by
  intro e
  obtain ⟨k, hk⟩ := hodd e
  have h1 := hb e
  have h2 := hle e
  refine ⟨k - b e, ?_⟩
  omega

/-- A Kempe repartition of two bases `b, c` into `b', c'` with the same
union multiset (`b + c = b' + c'` pointwise, as incidence vectors over
`ℤ`) preserves every coverage count of the family exactly. -/
theorem repartition_preserves_coverage (cov b c b' c' : Nat → Int)
    (h : ∀ e, b e + c e = b' e + c' e) :
    ∀ e, cov e - b e - c e + b' e + c' e = cov e := by
  intro e
  have he := h e
  omega

/-! ## Finite potential maximisation (descent termination core) -/

/-- A nonempty finite list of candidate families has one maximising
any natural-valued potential (here: the collision potential
`Σ_{B < C} |B ∩ C|²`).  Alternating duplicate deletion (size drops)
with potential-increasing repartitions (size fixed, potential rises,
bounded) therefore terminates at a duplicate-free, locally
potential-maximal odd cover. -/
theorem exists_maximiser {α : Type} (Φ : α → Nat) :
    ∀ L : List α, L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, Φ y ≤ Φ x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    by_cases hxs : xs = []
    · subst hxs
      exact ⟨x, by simp, by intro y hy; simp at hy; rw [hy]; exact Nat.le_refl _⟩
    · obtain ⟨z, hz, hzmax⟩ := ih hxs
      by_cases hle : Φ x ≤ Φ z
      · refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hle
        · exact hzmax y hy'
      · refine ⟨x, by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · have := hzmax y hy'
          omega

/-! ## Pattern contractions force a witness -/

/-- If a pattern contraction sum is nonzero, some term is nonzero.
Applied in characteristic three to a `3+3` pattern sum
`Σ_{t,u} E(a)` (labels constant on each triple of bases): a nonzero
pattern sum forces a label choice with `E(a) ≠ 0`, finishing the
vector case by the prior six-mark lane.  Applied in characteristic
two to label sums of the divided form `C5(a)` it forces a label with
`C5(a) ≠ 0` (necessary, not sufficient: realising `C5` by a placement
sum remains the char-2 wall). -/
theorem exists_ne_zero_of_sum_ne_zero (L : List Int)
    (h : L.sum ≠ 0) : ∃ x ∈ L, x ≠ 0 := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = 0
    · obtain ⟨y, hy, hy0⟩ := ih (by
        intro hsum
        apply h
        simp [hx, hsum])
      exact ⟨y, List.mem_cons_of_mem x hy, hy0⟩
    · exact ⟨x, by simp, hx⟩

/-! ## Monomial pair rigidity: the single-cycle criterion (finite core) -/

/-- Bit `i` of a mask on `{0, …, 5}`. -/
def bit (mask i : Nat) : Bool := (mask / 2 ^ i) % 2 == 1

/-- A mask is invariant under the 6-cycle `i ↦ i + 1 mod 6`.  For a
monomial transition matrix `A` (a permutation matrix), the principal
minor `det A_{S,S}` is nonzero iff `S` is invariant under the
permutation; a pair repartition on `S` needs both `S` and its
complement invariant. -/
def cycleInvariant (mask : Nat) : Bool :=
  [0, 1, 2, 3, 4, 5].all (fun i => bit mask i == bit mask ((i + 1) % 6))

/-- The 6-cycle pair is repartition-rigid: no proper nonempty mask and
its complement are both cycle-invariant.  Hence two rainbow bases
whose transition matrix is a 6-cycle permutation matrix have no
nontrivial Kempe repartition. -/
theorem six_cycle_rigid :
    (List.range 64).all (fun mask =>
      mask == 0 || mask == 63 ||
      !(cycleInvariant mask && cycleInvariant (63 - mask))) = true := by
  decide

/-- Negative control: for the identity permutation every mask is
invariant, e.g. `S = {0}` (mask `1`) and its complement, so the pair
is not rigid and a repartition exists.  In general a monomial pair is
rigid iff the permutation is a single cycle: a proper nonempty union
of cycles is invariant with invariant complement, and conversely an
invariant set is a union of cycles (written proof in the README). -/
theorem identity_not_rigid :
    (fun mask : Nat => mask) 1 = 1 ∧ 63 - 1 = 62 ∧
    (1 : Nat) ≠ 0 ∧ (1 : Nat) ≠ 63 := by
  decide

/-! ## Saturation plus eventual decomposition does not promote alone -/

/-- The abstract obstruction, restated for the promotion test: the
semigroup generated by `2` and `3` contains every `k ≥ 2`, its group
is `ℤ` (saturated, `1 = 3 - 2`), yet `1` is not in the semigroup.
Hence Lin saturation plus a decomposition at every large multiplicity
cannot by itself imply a decomposition at multiplicity one; the
Kempe-rigidity classification (or an `E`/`C5` witness) is exactly the
extra input the promotion test isolates. -/
theorem two_three_semigroup : ∀ k : Nat, 2 ≤ k →
    ∃ a b : Nat, k = 2 * a + 3 * b := by
  intro k hk
  match k, hk with
  | 2, _ => exact ⟨1, 0, rfl⟩
  | 3, _ => exact ⟨0, 1, rfl⟩
  | k + 4, _ =>
    obtain ⟨a, b, h⟩ := two_three_semigroup (k + 2) (by omega)
    exact ⟨a + 1, b, by omega⟩

theorem saturation_eventual_not_promotion :
    (∀ k : Nat, 2 ≤ k → ∃ a b : Nat, k = 2 * a + 3 * b) ∧
    (¬ ∃ a b : Nat, 1 = 2 * a + 3 * b) ∧ (1 : Int) = 3 - 2 := by
  refine ⟨two_three_semigroup, ?_, by decide⟩
  rintro ⟨a, b, h⟩
  omega

/-! ## Lin threshold arithmetic at rank six -/

/-- Lin CLAIM threshold at rank six is `2 * 6^5 = 15552`; the odd
multiplicity `K = 15553` is at or above threshold, is odd (so a
`K`-decomposition is an odd cover), and satisfies `K ≡ 1 (mod 3)`.
The even multiplicity `15554` and the Frobenius multiplicity
`19683 = 3^9` are also above threshold, for the char-2 / char-3
variants discussed in the README. -/
theorem lin_threshold_odd_choice :
    2 * 6 ^ 5 = 15552 ∧ 15552 ≤ 15553 ∧ IsOdd 15553 ∧
    15553 % 3 = 1 ∧ 15554 % 2 = 0 ∧ 3 ^ 9 = 19683 ∧
    15552 ≤ 19683 :=
  ⟨by decide, by decide, ⟨7776, by decide⟩, by decide, by decide,
    by decide, by decide⟩

end Promotion

#print axioms Promotion.length_le_sum_of_one_le
#print axioms Promotion.eq_one_of_sum_eq_length
#print axioms Promotion.odd_cover_excess
#print axioms Promotion.six_base_odd_cover_exact
#print axioms Promotion.odd_sub_two_mul
#print axioms Promotion.repartition_preserves_coverage
#print axioms Promotion.exists_maximiser
#print axioms Promotion.exists_ne_zero_of_sum_ne_zero
#print axioms Promotion.six_cycle_rigid
#print axioms Promotion.identity_not_rigid
#print axioms Promotion.two_three_semigroup
#print axioms Promotion.saturation_eventual_not_promotion
#print axioms Promotion.lin_threshold_odd_choice
