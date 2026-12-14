module

public import FCBridge
public import LocalLift
public import Transfer
public import Audit

@[expose] public section

/-! # Exact formulations in the minimax convention of Formal Conjectures -/

namespace ProofAtlas500.Publication
open ZarembaConjecture ProofAtlas500.Zaremba

theorem same (q a : ℕ) : partialQuotients q a = quotients q a := by
  induction a using Nat.strong_induction_on generalizing q with
  | ind a ih =>
    cases a with
    | zero => rw [partialQuotients, quotients, ite_eq_left rfl]
    | succ a =>
      rw [partialQuotients, quotients, ite_eq_right (Nat.succ_ne_zero _),
        ih _ (Nat.mod_lt _ (Nat.succ_pos _))]

theorem match_bound {q k : ℕ} (hq : 2 ≤ q) :
    minmaxPartialQuotient q ≤ k ↔ Bound q k := by
  rw [minmax_le_iff hq]
  simp only [Bound, same]

/-- Shulga’s radical bound, with the two power families excluded. -/
theorem radical (q : ℕ) (hq : 2 ≤ q)
    (h₂ : ∀ n : ℕ, q ≠ 2^n) (h₃ : ∀ n : ℕ, q ≠ 3^n) :
    minmaxPartialQuotient q ≤ (∏ p ∈ q.primeFactors, p) - 1 :=
  (match_bound hq).mpr (shulga q hq h₂ h₃)

/-- The product bound only needs to hold separately for each column of bits. -/
theorem binary (q k : ℕ) (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hc : ∀ i : ℕ, (∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2^i % 2)) ≤ k+1) :
    minmaxPartialQuotient q ≤ k :=
  (match_bound hq).mpr (binary_bound hq hk hc)

/-- The best uniform bound on the specified family is exactly five. -/
theorem sharp_family : spectrum Covered = 5 :=
  (spectrum_eq_five_iff covered_six).mpr fun q h hq =>
    (match_bound hq).mpr (covered_bound q h hq)

/-- The global sharp assertion reduces to the complementary denominators. -/
theorem remaining :
    maxminmaxPartialQuotient = 5 ↔
      ∀ q : ℕ, 2 ≤ q → ¬ Covered q → minmaxPartialQuotient q ≤ 5 :=
  by
    rw [maxminmax_eq_five_iff]
    constructor
    · exact fun h q hq _ => (minmax_le_iff hq).mpr (h q hq)
    · intro h q hq
      apply (minmax_le_iff hq).mp
      by_cases hc : Covered q
      · exact (match_bound hq).mpr (covered_bound q hc hq)
      · exact h q hq hc

/-- Arbitrarily large reduced lifts simultaneously realize both residues with digits at most two. -/
theorem local_pairs (m N q a : ℕ) (hm : 0 < m) (hc : a.Coprime q) :
    ∃ Q A : ℕ, N ≤ Q ∧ Q % m = q % m ∧ A % m = a % m ∧ 1 ≤ A ∧ A < Q ∧
      A.Coprime Q ∧ ∀ d ∈ partialQuotients Q A, d ≤ 2 :=
  by
    simp only [same]
    exact LocalLift.simultaneous m N q a hm hc

/-- Every denominator has arbitrarily large multiples with digit bound two. -/
theorem large_multiples (q N : ℕ) (hq : 2 ≤ q) :
    ∃ t : ℕ, N ≤ t ∧ minmaxPartialQuotient (t*q) ≤ 2 :=
  by
    obtain ⟨Q,A,hN,hQ,_,ha,lt,co,dig⟩ :=
      local_pairs q (N*q) 0 1 (by omega) (by decide)
    rw [Nat.zero_mod] at hQ
    obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero hQ
    rw [Nat.mul_comm q t] at *
    exact ⟨t,Nat.le_of_mul_le_mul_right hN (by omega),
      (minmax_le_iff (by omega)).mpr ⟨A,ha,lt,co,dig⟩⟩

/-- A bound for a multiple transfers back with explicit loss in the multiplier. -/
theorem descent (q t k : ℕ) (hq : 2 ≤ q) (ht : 0 < t)
    (h : minmaxPartialQuotient (t*q) ≤ k) :
    minmaxPartialQuotient q ≤ t*(k+2)-1 :=
  (match_bound hq).mpr (Transfer.descend hq ht
    ((match_bound (hq.trans (Nat.le_mul_of_pos_left _ ht))).mp h))

theorem descent_two (q t k : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t)
    (h : minmaxPartialQuotient (t*q) ≤ k) :
    minmaxPartialQuotient q ≤ t*(k+2)-2 :=
  (match_bound hq).mpr (Transfer.descend_two hq ht
    ((match_bound (hq.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < t)))).mp h))

/-- Minimax consequence of the upper cut for the residue rule. -/
theorem descent_cut (q t k j : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hi : k*t*t < (j+1)*(j+1)+k*(j+1)*t)
    (h : minmaxPartialQuotient (t*q) ≤ k) :
    minmaxPartialQuotient q ≤ t*k+2*j :=
  (match_bound hq).mpr (Transfer.descend_cut hk ht hi hq
    ((match_bound (hq.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < t)))).mp h))

/-- Uniform Zaremba is equivalent to bounded multipliers and digits on proper multiples. -/
theorem uniform_iff :
    maxminmaxPartialQuotient < ⊤ ↔ ∃ C k : ℕ, ∀ q : ℕ, 2 ≤ q →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ C ∧ minmaxPartialQuotient (t*q) ≤ k :=
  by
    rw [maxminmax_lt_top_iff]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨2,k,fun q hq => ⟨2,le_rfl,le_rfl,
        (minmax_le_iff (by omega)).mpr (h _ (by omega))⟩⟩
    · rintro ⟨C,k,h⟩
      refine ⟨C*(k+2)-1,?_⟩
      intro q hq
      obtain ⟨t,ht,le,b⟩ := h q hq
      exact (minmax_le_iff hq).mp ((descent q t k hq (by omega) b).trans
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ le) _))

end ProofAtlas500.Publication
