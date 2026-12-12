/-!
# Erdős 460 — cumulative-deficit mechanism (core-only Lean 4.36, no Mathlib)

Anchored problem: `a₀ = 0, a₁ = 1`, `aₖ` least `> aₖ₋₁` with
`gcd(n - aₖ, n - aᵢ) = 1` for all `i < k`. Does `∑_{0 < aᵢ < n} 1/aᵢ → ∞`
as `n → ∞`? This file does **not** solve it. It certifies the exact
mechanism whose missing ingredient is one named flip lemma:

* **Flip lemma (open, not assumed anywhere below as a fact about 460):**
  there is a potential `Φₖ` over dyadic blocks `a ∈ [2ᵏ, 2ᵏ⁺¹)` and a
  constant `c > 0` such that every block pays `gainₖ + (Φₖ₊₁ - Φₖ) ≥ c`
  while `Φ` grows sublinearly in the number of blocks, uniformly in `n`.
  In scaled-integer form the per-block payment is
  `D k + c ≤ D (k+1) + g k` with `2 * D m ≤ m * c + 2 * B`.

What is proved here, from first principles:

1. `cumulative_deficit_telescope` — per-block payments accumulate:
   `D 0 + m * c ≤ D m + ∑_{k<m} g k`. No block can quietly default;
   unpaid gain is forced into the deficit ledger.
2. `gain_unbounded_of_sublinear_deficit` — if the deficit ledger is
   sublinear (`2 * D m ≤ m * c + 2 * B`), total gain exceeds any bound.
   Contrapositively (`deficit_must_grow_of_bounded_gain`), bounded gain
   forces the ledger to grow linearly: that growth is the obstruction a
   counterexample to 460 would have to exhibit, in a checkable form.
3. `rough_not_blocked_by_earlier` / `rough_not_blocked_by_n` — the two
   forcing facts a potential must be built from, with sharp boundaries:
   a prime factor `p ≥ a` of `n - a` cannot block via an earlier term `aᵢ ≥ 1`
   (the difference `a - aᵢ` is a nonzero multiple of `p` below `p`),
   while blocking via `a₀ = 0` needs the strict `p > a` (`p = a` really
   can divide `n`). Hence rough `a` (all prime factors of `n - a`
   exceeding `a`) are forced into the sequence.
4. `owner_unique` — each prime owns at most one selected offset:
   two selected offsets divisible by `p` with coprime offsets force
   `p = 1`. Owner budget is spent once; that is what a sublinear
   potential has to charge against.
5. `gainSum_split` — gains compose over concatenated block ranges, so
   the criterion can be applied scale-range by scale-range.

The restricted-shell route (good/bad restricted sums on their own) is
dead for this lane: it produces no per-block payment alternative.
Raw harmonic deficit `H - S` is also a dead potential: computationally
it grows ≈ 0.59 per dyadic block while gain is ≈ 0.09 (see `check.py`),
so it is linear, not sublinear. The novel content demanded is a
potential with both properties at once; everything downstream of it
is certified below.
-/

/-- Total scaled gain over the first `m` blocks. -/
def gainSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => gainSum g m + g m

/-- Gains compose over concatenated block ranges. -/
theorem gainSum_split (g : Nat → Nat) (m k : Nat) :
    gainSum g (m + k) = gainSum g m + gainSum (fun i => g (m + i)) k := by
  induction k with
  | zero => simp [gainSum]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]
    show gainSum g (m + k) + g (m + k)
        = gainSum g m + (gainSum (fun i => g (m + i)) k + g (m + k))
    omega

/-- **Cumulative-deficit telescope.** If every block pays
`D k + c ≤ D (k+1) + g k` (gain, or deficit growth, at least `c`),
then after `m` blocks the payments have accumulated exactly:
nothing is lost between blocks. -/
theorem cumulative_deficit_telescope
    (D g : Nat → Nat) (c : Nat)
    (step : ∀ k, D k + c ≤ D (k + 1) + g k) :
    ∀ m, D 0 + m * c ≤ D m + gainSum g m := by
  intro m
  induction m with
  | zero => simp [gainSum]
  | succ m ih =>
    have hstep := step m
    have hmul : (m + 1) * c = m * c + c := by
      rw [Nat.add_mul, Nat.one_mul]
    show D 0 + (m + 1) * c ≤ D (m + 1) + gainSum g (m + 1)
    rw [hmul]
    show D 0 + (m * c + c) ≤ D (m + 1) + (gainSum g m + g m)
    omega

/-- **Bounded gain forces linear deficit growth.** This is the exact
obstruction shape: a counterexample family for 460, fed through any
per-block payment potential, must show its ledger growing linearly
in the number of blocks. -/
theorem deficit_must_grow_of_bounded_gain
    (D g : Nat → Nat) (c K : Nat)
    (step : ∀ k, D k + c ≤ D (k + 1) + g k)
    (m : Nat) (hgain : gainSum g m ≤ K) :
    D 0 + m * c ≤ D m + K := by
  have h := cumulative_deficit_telescope D g c step m
  omega

/-- **Sublinear deficit ⇒ unbounded gain.** If the ledger satisfies
`2 * D m ≤ m * c + 2 * B` at every horizon `m` (deficit at most half
the per-block rate, plus a fixed budget `B`), then total gain exceeds
every bound `K`. Applied with `m ≈ log₂ n` blocks this is exactly the
divergence shape 460 asks for — conditional on constructing `D`. -/
theorem gain_unbounded_of_sublinear_deficit
    (D g : Nat → Nat) (c B : Nat) (hc : 0 < c)
    (step : ∀ k, D k + c ≤ D (k + 1) + g k)
    (sublinear : ∀ m, 2 * D m ≤ m * c + 2 * B) :
    ∀ K, ∃ m, K < gainSum g m := by
  intro K
  refine ⟨2 * K + 2 * B + 1, ?_⟩
  have h := cumulative_deficit_telescope D g c step (2 * K + 2 * B + 1)
  have hsub := sublinear (2 * K + 2 * B + 1)
  have hrate : 2 * K + 2 * B + 1 ≤ (2 * K + 2 * B + 1) * c :=
    Nat.le_mul_of_pos_right _ hc
  omega

/-- **Rough forcing, earlier-term blocker (sharp boundary `p ≥ a`).**
If `0 < aᵢ < a`, `a + d = aᵢ + dᵢ` (both offsets from the same `n`), and
`p ≥ a` divides both offsets `d = n - a` and `dᵢ = n - aᵢ`, we get a
contradiction: `a - aᵢ` would be a positive multiple of `p` strictly
below `p`. No primality is needed. -/
theorem rough_not_blocked_by_earlier
    {a ai d di p : Nat} (hai0 : 0 < ai) (hai : ai < a) (hpa : a ≤ p)
    (hsum : a + d = ai + di) (hpd : p ∣ d) (hpdi : p ∣ di) : False := by
  obtain ⟨x, rfl⟩ := hpd
  obtain ⟨y, rfl⟩ := hpdi
  -- `di > d`, so `y > x` (as `p ≥ a > ai ≥ 0`, hence `p > 0`).
  have hp : 0 < p := by omega
  have hgt : p * x < p * y := by omega
  have hyx : x < y := Nat.lt_of_mul_lt_mul_left hgt
  obtain ⟨k, hk⟩ : ∃ k, y = x + k ∧ 0 < k := ⟨y - x, by omega, by omega⟩
  obtain ⟨hk1, hk2⟩ := hk
  subst hk1
  rw [Nat.mul_add] at hsum
  have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk2
  omega

/-- **Rough forcing, `a₀ = 0` blocker (sharp boundary `p > a`).**
If `0 < a < p`, `a + d = n`, and `p` divides both `d = n - a` and `n`,
contradiction: `p` would divide `a`, a positive number below `p`.
The strict inequality is necessary: `p = a` can divide `n`
(e.g. `n = 6, a = 3, d = 3, p = 3`), which `check.py` verifies. -/
theorem rough_not_blocked_by_n
    {a d n p : Nat} (ha : 0 < a) (hpa : a < p)
    (hsum : a + d = n) (hpd : p ∣ d) (hpn : p ∣ n) : False := by
  obtain ⟨x, rfl⟩ := hpd
  obtain ⟨y, rfl⟩ := hpn
  have hgt : p * x < p * y := by omega
  have hyx : x < y := Nat.lt_of_mul_lt_mul_left hgt
  obtain ⟨k, hk1, hk2⟩ : ∃ k, y = x + k ∧ 0 < k :=
    ⟨y - x, by omega, by omega⟩
  subst hk1
  rw [Nat.mul_add] at hsum
  have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk2
  omega

/-- **Owner uniqueness.** Two selected offsets are coprime; a prime
(or any `p > 1`) dividing both would divide their gcd. Each owner is
spent at most once — the budget a sublinear potential charges against. -/
theorem owner_unique {p d₁ d₂ : Nat}
    (h₁ : p ∣ d₁) (h₂ : p ∣ d₂) (hcop : Nat.Coprime d₁ d₂) : p = 1 := by
  have h : p ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd h₁ h₂
  rw [hcop] at h
  exact Nat.dvd_one.mp h

#print axioms gainSum_split
#print axioms cumulative_deficit_telescope
#print axioms deficit_must_grow_of_bounded_gain
#print axioms gain_unbounded_of_sublinear_deficit
#print axioms rough_not_blocked_by_earlier
#print axioms rough_not_blocked_by_n
#print axioms owner_unique
