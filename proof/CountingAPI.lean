module
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős #241 — counting API (classical core, conditional analytic interface)

Exact `B_r` interface matching Formal Conjectures `Erdos241.f`:
equal `r`-fold multiset sums from `A` force equal multisets.
Everything unconditional here is elementary counting.  The Green/White
analytic input is an explicit hypothesis (`GreenWhiteInput`), never an
premise and never claimed: White 2024 `μ₂² ≥ 0.574636066` (published, not
ours) would feed it through Green's argument; that implication is the
wall, as is Draft #103's square-energy `γ < 16/25` counting lemma.
-/

open Finset Filter
open scoped Asymptotics

namespace Erdos241Counting

/-- FC-exact `B_r` property. -/
def IsBr (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- FC-exact extremal function `f N r`. -/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦ IsBr r A)
  candidates.sup card

theorem card_le_f {N r : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : IsBr r A) : A.card ≤ f N r := by
  unfold f
  apply Finset.le_sup
  simp [hA, hB]

theorem exists_maximizer (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsBr r A ∧ A.card = f N r := by
  classical
  set candidates := (Icc 1 N).powerset.filter (fun A ↦ IsBr r A) with hc
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [hc, mem_filter, mem_powerset, empty_subset, true_and]
    intro m₁ m₂ h1 h2 hm1 hm2 _
    by_cases hr : r = 0
    · subst hr
      rw [Multiset.card_eq_zero.mp h1, Multiset.card_eq_zero.mp h2]
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := m₁) (by intro hm; rw [hm] at h1; simp at h1; omega)
      exact absurd (hm1 x hx) (by simp)
  obtain ⟨A, hA, hmax⟩ := candidates.exists_max_image card hne
  simp only [hc, mem_filter, mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, le_antisymm (card_le_f hA.1 hA.2) ?_⟩
  unfold f
  apply Finset.sup_le
  intro B hB
  exact hmax B (by simpa [hc] using hB)

/-- Padding: `B_{r+1}` implies `B_r` for nonempty `A`. -/
theorem isBr_of_succ {r : ℕ} {A : Finset ℕ} (hne : A.Nonempty)
    (h : IsBr (r + 1) A) : IsBr r A := by
  obtain ⟨a₀, ha₀⟩ := hne
  intro m₁ m₂ h1 h2 hm1 hm2 hsum
  have key := h (a₀ ::ₘ m₁) (a₀ ::ₘ m₂) (by simp [h1]) (by simp [h2])
    (by intro x hx; simp at hx; rcases hx with rfl | hx; exacts [ha₀, hm1 x hx])
    (by intro x hx; simp at hx; rcases hx with rfl | hx; exacts [ha₀, hm2 x hx])
    (by simp [hsum])
  exact (Multiset.cons_inj_right a₀).mp key

theorem isBr_empty (r : ℕ) : IsBr r ∅ := by
  intro m₁ m₂ h1 h2 hm1 hm2 _
  induction r with
  | zero =>
      rw [Multiset.card_eq_zero.mp h1, Multiset.card_eq_zero.mp h2]
  | succ r _ =>
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := m₁) (by intro hm; simp [hm] at h1)
      exact absurd (hm1 x hx) (by simp)

theorem isBr_singleton (r a : ℕ) : IsBr r {a} := by
  intro m₁ m₂ h1 h2 hm1 hm2 _
  have e1 : m₁ = Multiset.replicate r a := by
    apply Multiset.eq_replicate.mpr
    exact ⟨h1, fun x hx => by have := hm1 x hx; simpa using this⟩
  have e2 : m₂ = Multiset.replicate r a := by
    apply Multiset.eq_replicate.mpr
    exact ⟨h2, fun x hx => by have := hm2 x hx; simpa using this⟩
  rw [e1, e2]

/-- Falsifier control: `{1,2,3}` is not `B₃` (`1+1+3 = 1+2+2`). -/
theorem not_isB3_123 : ¬ IsBr 3 {1, 2, 3} := by
  intro h
  have key := h {1, 1, 3} {1, 2, 2} (by decide) (by decide)
    (by intro x hx; fin_cases hx <;> simp)
    (by intro x hx; fin_cases hx <;> simp) (by decide)
  have hc1 := congrArg (Multiset.count 1) key
  simp at hc1

/-- Stars-and-bars counting bound: the `C(m+r-1, r)` distinct `r`-sums
lie in `[r, rN]`. -/
theorem choose_le {N r : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : IsBr r A) :
    Nat.choose (A.card + r - 1) r ≤ r * N + 1 - r := by
  classical
  -- Sum map on `Sym A r`, injective by `IsBr`.
  set S : Sym {x // x ∈ A} r → ℕ :=
    fun s => (s.1.map Subtype.val).sum with hS
  have hinj : Function.Injective S := by
    intro s t hst
    apply Subtype.ext
    -- Push the subtype multisets down to `ℕ`.
    have hmap : s.1.map Subtype.val = t.1.map Subtype.val := by
      apply hB
      · simp
      · simp
      · intro x hx
        simp only [Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact y.2
      · intro x hx
        simp only [Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact y.2
      · exact hst
    -- `Subtype.val` is injective, so the subtype multisets agree.
    exact Multiset.map_injective Subtype.val_injective hmap
  have hmem : ∀ s : Sym {x // x ∈ A} r, S s ∈ Icc r (r * N) := by
    intro s
    have hcard : (s.1.map Subtype.val).card = r := by simp
    rw [mem_Icc]
    constructor
    · have := Multiset.card_nsmul_le_sum (s := s.1.map Subtype.val) (a := 1) (by
        intro x hx
        simp only [Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact (mem_Icc.mp (hA y.2)).1)
      simpa [hS, hcard] using this
    · have := Multiset.sum_le_card_nsmul (s := s.1.map Subtype.val) (n := N) (by
        intro x hx
        simp only [Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact (mem_Icc.mp (hA y.2)).2)
      simpa [hS, hcard, mul_comm] using this
  have hcard_le : Fintype.card (Sym {x // x ∈ A} r) ≤ (Icc r (r * N)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn S (fun s _ => hmem s) ?_
    intro s _ t _ hst
    exact hinj hst
  rw [Sym.card_sym_eq_choose] at hcard_le
  simp only [Fintype.card_coe, Nat.card_Icc] at hcard_le
  omega

/-- `r = 3` corollary in polynomial form. -/
theorem cube_le {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : IsBr 3 A) : A.card ^ 3 ≤ 18 * N := by
  have h := choose_le hA hB
  set m := A.card with hm
  have e3 := Nat.choose_succ_right_eq (m + 2) 2
  have e2 := Nat.choose_succ_right_eq (m + 2) 1
  have e1 : Nat.choose (m + 2) 1 = m + 2 := Nat.choose_one_right _
  simp only [show m + 3 - 1 = m + 2 from by omega] at h
  simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega,
    show (2 : ℕ) + 1 = 3 from rfl, show (1 : ℕ) + 1 = 2 from rfl] at e3 e2
  have h6 : (m + 2).choose 3 * 6 = m * (m + 1) * (m + 2) := by
    linear_combination 2 * e3 + m * e2 + m * (m + 1) * e1
  have hcube : m ^ 3 ≤ m * (m + 1) * (m + 2) := by nlinarith [Nat.zero_le m]
  have hN : (m + 2).choose 3 * 6 ≤ 18 * N := by omega
  omega

/-- Difference count `r_{A-A}(x)` over `ℤ`. -/
def diffCount (A : Finset ℕ) (x : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => (p.1 : ℤ) - p.2 = x)).card

/-- Sidon (`B₂`) energy input: a nonzero difference has at most one
ordered representation. -/
theorem diffCount_le_one_of_isB2 {A : Finset ℕ} (hB : IsBr 2 A)
    {x : ℤ} (hx : x ≠ 0) : diffCount A x ≤ 1 := by
  rw [diffCount, Finset.card_le_one]
  intro p hp q hq
  simp only [mem_filter, mem_product] at hp hq
  obtain ⟨⟨hp1, hp2⟩, hpx⟩ := hp
  obtain ⟨⟨hq1, hq2⟩, hqx⟩ := hq
  have hsum : p.1 + q.2 = q.1 + p.2 := by
    have : (p.1 : ℤ) + q.2 = q.1 + p.2 := by linarith [hpx, hqx]
    exact_mod_cast this
  have key := hB {p.1, q.2} {q.1, p.2} (by simp) (by simp)
    (by intro y hy; fin_cases hy <;> assumption)
    (by intro y hy; fin_cases hy <;> assumption)
    (by simp [hsum])
  have hmem : p.1 ∈ ({q.1, p.2} : Multiset ℕ) := by
    rw [← key]; simp
  rcases (by simpa using hmem : p.1 = q.1 ∨ p.1 = p.2) with h1 | h1
  · apply Prod.ext h1
    omega
  · exfalso
    apply hx
    rw [← hpx, h1]
    simp

/-- White benchmark arithmetic (published constant, not ours):
`(2 / 0.574636066) ≤ 1.5155 ^ 3 < 7 / 2`, so White's constant beats
Green's `(7/2)^{1/3}` at the level of cubes. -/
theorem white_cube_lt_green : (1.5155 : ℝ) ^ 3 < 7 / 2 := by norm_num

theorem white_benchmark_cube :
    2 / (0.574636066 : ℝ) ≤ (1.5155 : ℝ) ^ 3 := by norm_num

/-- The analytic Green/White input, as an explicit hypothesis.
`c` is a lower bound for `μ₂²`; Green used `c = 4/7`, White
`c = 0.574636066`.  Proving this from `c` is the wall. -/
def GreenWhiteInput (c : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (f N 3 : ℝ) ≤
      ((2 / c) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

/-- Conditional assembly: the FC White-variant statement is exactly
`GreenWhiteInput 0.574636066`.  No analytic content is claimed. -/
theorem fc_white_of_input (h : GreenWhiteInput 0.574636066) :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ N in atTop, (f N 3 : ℝ) ≤
        ((2 / 0.574636066 : ℝ) ^ ((1 : ℝ) / 3) + ε N) *
          (N : ℝ) ^ ((1 : ℝ) / 3) :=
  h

/-- Boundary: `f 0 3 = 0` (only the empty candidate). -/
theorem f_zero : f 0 3 = 0 := by
  obtain ⟨A, hA, -, hcard⟩ := exists_maximizer 0 3
  have : A = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have := hA hx
    simp at this
  rw [← hcard, this]
  simp

#print axioms card_le_f
#print axioms exists_maximizer
#print axioms isBr_of_succ
#print axioms choose_le
#print axioms cube_le
#print axioms diffCount_le_one_of_isB2
#print axioms white_benchmark_cube
#print axioms fc_white_of_input
#print axioms not_isB3_123
#print axioms f_zero

end Erdos241Counting
