/-!
# Erdős #1142: the covering obstruction (core Lean only)

FC target (google-deepmind/formal-conjectures@599cfdfc,
`FormalConjectures/ErdosProblems/1142.lean`, category research open):
`Infinite {n | Erdos1142Prop n}`, where `Erdos1142Prop n` is
`2 < n ∧ ∀ k, 0 < k → 2^k < n → (n - 2^k).Prime`.
That infinitude is OPEN and is not claimed here.

What is proved here is the exact mechanism behind every finite
exclusion search (Mientka–Weitzenkamp 1969, no examples in
`(105, 2^44]`): if the powers `2^k (1 ≤ k ≤ t)` cover every nonzero
residue mod a prime `q` (i.e. 2 is a primitive root mod q and
`t ≥ q-1`), then any #1142 number `n` with `2^k + q < n` for all
`k ≤ t` must be divisible by `q` — otherwise some `n - 2^k` is a
multiple of `q` exceeding `q`, hence composite.

`Prime` below is a decidable no-proper-divisor check, equivalent to
Mathlib's `Nat.Prime`; it is restated so this file is core-Lean only
and kernel-checkable with no imports.  The bridge to the FC
statement is definitional unfolding plus that equivalence, and is
NOT formalized here (exact wall for the FC-facing package).

Label: THEOREM (classical covering mechanism, formalized).
No novelty claim; no infinitude/finitude claim.
-/

namespace Erdos1142Covering

/-- Decidable primality check: no divisor `d` with `1 < d < p`. -/
def isPrimeB (p : Nat) : Bool :=
  (List.range p).all fun d => d ≤ 1 || !(p % d == 0)

/-- Elementary primality, via the decidable check. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ isPrimeB p = true

/-- A prime has no proper divisor exceeding 1. -/
theorem prime_false_of_dvd {p q : Nat} (hp : Prime p)
    (hq1 : 1 < q) (hqp : q < p) (hd : q ∣ p) : False := by
  have h := (List.all_eq_true.mp hp.2) q (List.mem_range.mpr hqp)
  have hmod : p % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [hmod] at h
  have h2 : (decide (q ≤ 1) || false) = true := h
  rw [Bool.or_false] at h2
  have : q ≤ 1 := of_decide_eq_true h2
  omega

/-- FC `Erdos1142Prop`, restated with the elementary `Prime`. -/
def Prop1142 (n : Nat) : Prop :=
  2 < n ∧ ∀ k, 0 < k → 2 ^ k < n → Prime (n - 2 ^ k)

/-- **Covering obstruction.**  If `2^k (1 ≤ k ≤ t)` hits every
nonzero residue mod the prime `q`, and `n` satisfies the #1142
property with room to spare (`2^k + q < n` for `k ≤ t`), then
`q ∣ n`. -/
theorem dvd_of_cover {n q t : Nat} (hq : Prime q)
    (hcover : ∀ r, 0 < r → r < q → ∃ k, 1 ≤ k ∧ k ≤ t ∧ 2 ^ k % q = r)
    (hn : Prop1142 n)
    (hlt : ∀ k, 1 ≤ k → k ≤ t → 2 ^ k + q < n) :
    q ∣ n := by
  by_cases hdvd : q ∣ n
  · exact hdvd
  · exfalso
    have hqpos : 0 < q := by have := hq.1; omega
    have hr0 : 0 < n % q := by
      rcases Nat.eq_zero_or_pos (n % q) with h0 | hpos
      · exact absurd (Nat.dvd_iff_mod_eq_zero.mpr h0) hdvd
      · exact hpos
    have hrq : n % q < q := Nat.mod_lt n hqpos
    obtain ⟨k, hk1, hkt, hkmod⟩ := hcover (n % q) hr0 hrq
    have hroom := hlt k hk1 hkt
    have hpow : 2 ^ k < n := by omega
    have hprime := hn.2 k (by omega) hpow
    have hdvdsub : q ∣ n - 2 ^ k := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hkmod])
    exact prime_false_of_dvd hprime (by have := hq.1; omega)
      (by omega) hdvdsub

theorem cover_3 : ∀ r, 0 < r → r < 3 →
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ 2 ^ k % 3 = r := by
  intro r hr0 hrq
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl
  all_goals first | exact ⟨2, by omega, by omega, by decide⟩ | exact ⟨1, by omega, by omega, by decide⟩

theorem cover_5 : ∀ r, 0 < r → r < 5 →
    ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ 2 ^ k % 5 = r := by
  intro r hr0 hrq
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  all_goals first | exact ⟨4, by omega, by omega, by decide⟩ | exact ⟨1, by omega, by omega, by decide⟩ | exact ⟨3, by omega, by omega, by decide⟩ | exact ⟨2, by omega, by omega, by decide⟩

theorem cover_11 : ∀ r, 0 < r → r < 11 →
    ∃ k, 1 ≤ k ∧ k ≤ 10 ∧ 2 ^ k % 11 = r := by
  intro r hr0 hrq
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨10, by omega, by omega, by decide⟩ | exact ⟨1, by omega, by omega, by decide⟩ | exact ⟨8, by omega, by omega, by decide⟩ | exact ⟨2, by omega, by omega, by decide⟩ | exact ⟨4, by omega, by omega, by decide⟩ | exact ⟨9, by omega, by omega, by decide⟩ | exact ⟨7, by omega, by omega, by decide⟩ | exact ⟨3, by omega, by omega, by decide⟩ | exact ⟨6, by omega, by omega, by decide⟩ | exact ⟨5, by omega, by omega, by decide⟩

theorem cover_13 : ∀ r, 0 < r → r < 13 →
    ∃ k, 1 ≤ k ∧ k ≤ 12 ∧ 2 ^ k % 13 = r := by
  intro r hr0 hrq
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨12, by omega, by omega, by decide⟩ | exact ⟨1, by omega, by omega, by decide⟩ | exact ⟨4, by omega, by omega, by decide⟩ | exact ⟨2, by omega, by omega, by decide⟩ | exact ⟨9, by omega, by omega, by decide⟩ | exact ⟨5, by omega, by omega, by decide⟩ | exact ⟨11, by omega, by omega, by decide⟩ | exact ⟨3, by omega, by omega, by decide⟩ | exact ⟨8, by omega, by omega, by decide⟩ | exact ⟨10, by omega, by omega, by decide⟩ | exact ⟨7, by omega, by omega, by decide⟩ | exact ⟨6, by omega, by omega, by decide⟩

theorem prime_3 : Prime 3 := ⟨by omega, by decide⟩

theorem prime_5 : Prime 5 := ⟨by omega, by decide⟩

theorem prime_11 : Prime 11 := ⟨by omega, by decide⟩

theorem prime_13 : Prime 13 := ⟨by omega, by decide⟩

theorem prime_103 : Prime 103 := ⟨by omega, by decide⟩

theorem prime_101 : Prime 101 := ⟨by omega, by decide⟩

theorem prime_97 : Prime 97 := ⟨by omega, by decide⟩

theorem prime_89 : Prime 89 := ⟨by omega, by decide⟩

theorem prime_73 : Prime 73 := ⟨by omega, by decide⟩

theorem prime_41 : Prime 41 := ⟨by omega, by decide⟩

/-- **Primorial forcing, first block.**  Any #1142 number
`n > 2^12 + 13 = 4109` is divisible by `3·5·11·13 = 2145`.
This is the candidate-thinning step of every exclusion search:
past `4109`, only multiples of 2145 can survive, and adjoining
each further primitive-root prime `q` (19, 29, 37, …) thins by
another factor `q` once `n > 2^(q-1) + q`. -/
theorem dvd_2145_of_prop1142 {n : Nat} (hn : Prop1142 n)
    (hnlarge : 4109 < n) : 2145 ∣ n := by
  have h3 : 3 ∣ n := dvd_of_cover prime_3 cover_3 hn (fun k _hk1 hkt => by
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hkt
    omega)
  have h5 : 5 ∣ n := dvd_of_cover prime_5 cover_5 hn (fun k _hk1 hkt => by
    have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hkt
    omega)
  have h11 : 11 ∣ n := dvd_of_cover prime_11 cover_11 hn (fun k _hk1 hkt => by
    have : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hkt
    omega)
  have h13 : 13 ∣ n := dvd_of_cover prime_13 cover_13 hn (fun k _hk1 hkt => by
    have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hkt
    omega)
  omega

/-- Positive control: 105, the largest known #1142 number. -/
theorem prop1142_105 : Prop1142 105 := by
  refine ⟨by omega, fun k hk hlt => ?_⟩
  have hk6 : k ≤ 6 := by
    rcases Nat.lt_or_ge k 7 with h | h
    · omega
    · have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
      omega
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_103
  · exact prime_101
  · exact prime_97
  · exact prime_89
  · exact prime_73
  · exact prime_41

/-- Falsifier control: 106 fails at k = 1 (106 - 2 = 104). -/
theorem not_prop1142_106 : ¬ Prop1142 106 := by
  intro hn
  have h := hn.2 1 (by omega) (by omega)
  exact prime_false_of_dvd h (by omega) (by omega)
    (show 8 ∣ 106 - 2 ^ 1 from by omega)

/-- Boundary control: the size hypothesis is load-bearing.
105 satisfies the property but `11 ∤ 105`; the covering argument
for q = 11 needs `2^10 + 11 < n`, which fails at n = 105. -/
theorem boundary_105_not_dvd_11 : ¬ (11 ∣ 105) := by omega

/-- Falsifier control for the cover hypothesis: q = 7 admits no
cover at any t, since `2^k % 7 ∈ {1, 2, 4}` never hits 3.
Non-primitive-root primes give only partial residue constraints —
the adversarial constraint on naive primorial forcing. -/
theorem no_cover_7 (t : Nat) :
    ¬ (∀ r, 0 < r → r < 7 → ∃ k, 1 ≤ k ∧ k ≤ t ∧ 2 ^ k % 7 = r) := by
  intro hcover
  obtain ⟨k, hk1, _hkt, hkmod⟩ := hcover 3 (by omega) (by omega)
  have hcycle : ∀ k, 2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      have hstep : 2 ^ (k + 1) % 7 = (2 * (2 ^ k % 7)) % 7 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_mod]
      rw [hstep]
      rcases ih with h | h | h <;> rw [h] <;> omega
  have := hcycle k
  omega

#print axioms dvd_of_cover
#print axioms dvd_2145_of_prop1142
#print axioms prop1142_105
#print axioms no_cover_7

end Erdos1142Covering
