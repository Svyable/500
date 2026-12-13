/-!
# Erdős 460 — cumulative-deficit flip: harmonic target, reuse charge,
# blocker localization (core-only Lean 4.36, no Mathlib)

Anchored problem: `a₀ = 0, a₁ = 1`, `aₖ` least `> aₖ₋₁` with
`gcd(n - aₖ, n - aᵢ) = 1` for all `i < k`. Does `∑_{0 < aᵢ < n} 1/aᵢ → ∞`
as `n → ∞`? **Pointwise 460 is open. Nothing here solves it, and
nothing here is submission-ready.**

## Why the target is harmonic in the block index

Split `a ∈ [1, n)` into dyadic blocks `Bₖ = [2ᵏ, 2ᵏ⁺¹)`, gain
`sₖ = ∑_{a ∈ Bₖ selected} 1/a`. Exact-rational computation on odd
primorials (`check_flip.py`) shows `sₖ ≈ 0.8/(k+1)`, **not** `sₖ ≥ c`:
a constant per-block payment `sₖ + (Φₖ₊₁ - Φₖ) ≥ c` with `Φ`
sublinear in the number of blocks `K ≈ log₂ n` would force
`∑ sₖ ≳ c·log₂ n`, the wrong shape (data: `∑ sₖ ≈ 0.8·log log n`).
The correct cumulative-deficit object (Dot's shape, pinned here) is

  `E_{c,C}(n) = ∑_{k : 2ᵏ > (log n)²} [c/(k+1) - sₖ - C·log n/(n(k+1))]₊`

i.e. `u(Bₖ) = 1/(k+1)`, `s(Bₖ) = sₖ`, penalty `C·(u(Bₖ)/n)·log n`.
The flip is: **`sup_n E_{c,C}(n) < ∞` for some `c > 0`** (then
divergence follows by the telescope below), **or** an explicit family
with `E_{c,C}` unbounded for every `c, C > 0`. Both are open; this
file certifies the exact mechanism around the flip and kills two
naive potentials computationally (see `check_flip.py`):

* constant payment per block — dead by shape (above);
* owner-mass `Φₖ = ∑_{p owned/anchor, p < 2ᵏ} 1/p` paying the
  harmonic target with `c = 1` — dead on the odd primorial
  `n = 4849845` at blocks `k = 18, 19, 20`: `ΔΦₖ = 0` exactly
  (no new owned prime below `2ᵏ⁺¹`) while `sₖ ≤ countₖ/2ᵏ < 1/(k+1)`
  by exact integer counts. A working `Φ` must charge *reuse* of
  already-owned blockers, not only new-owner mass.

## What is proved here (scaled-integer form, no reals)

Scaling by `L = 2ᴹ`: target `tₖ = L/(k+1)`, scaled gain
`gₖ = ⌈L·sₖ⌉`, scaled deficit `dₖ = tₖ - gₖ - penₖ` (truncated).
Then `dₖ ≤ L·[1/(k+1) - sₖ - penₖ/L]₊`, so bounded real `E`
bounds `∑ dₖ ≤ L·E`. The theorems:

1. `deficit_telescope` — `∑ tₖ ≤ ∑ dₖ + ∑ gₖ + ∑ penₖ` exactly.
   No block defaults quietly.
2. `harmonic_target_sum` — `∑_{k < 2ᵐ} L/(k+1) ≥ m·(L/2)` for
   `L = 2ᴹ`, `m ≤ M` (dyadic grouping; each meta-block pays `L/2`).
3. `gain_lower_of_bounded_deficit` — bounded scaled deficit forces
   scaled gain `≥ M·(L/2) - L·E - L`, i.e. `S(n) ≥ M/2 - E - 1`
   after unscaling (`M ≈ log₂ log₂ n`): the divergence shape,
   conditional on `sup E < ∞`.
4. `reuse_charge_bound` — if each block's deficit is charged to
   owners, `dₖ ≤ ∑_{p<P} w k p`, and each owner's total reuse is
   budgeted, `∑_{k<K} w k p ≤ W p`, then `∑ dₖ ≤ ∑ W p`.
   This is the exact form a working `Φ` must take: per-owner
   *summable reuse*, not one-shot owner mass. Naive weight
   `w k p = 1/p` reused every block violates the budget hypothesis
   linearly in `K` — that is the wall, stated checkably.
5. `blocker_lt_two_mul` / `anchor_blocker_le` — a prime blocking
   `a ∈ [x, 2x)` via an earlier term or via `a₀ = 0` satisfies
   `p < 2x` (resp. `p ≤ a`): blockers are always *local* to the
   block scale, so a reuse charge only ever involves owners
   `p < 2ᵏ⁺¹` at block `k`.
6. `owner_unique` — each prime owns at most one selected offset;
   owner budget is spent once as ownership, but *blocking* reuse
   is unlimited — the gap between 4's hypothesis and 6 is the flip.
-/

/-- Sum of a Nat sequence over the first `m` indices. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

theorem sumNat_add (f g : Nat → Nat) (m : Nat) :
    sumNat (fun k => f k + g k) m = sumNat f m + sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumNat (fun k => f k + g k) m + (f m + g m)
        = (sumNat f m + f m) + (sumNat g m + g m)
    omega

theorem sumNat_le {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) (m : Nat) :
    sumNat f m ≤ sumNat g m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    show sumNat f m + f m ≤ sumNat g m + g m
    have := h m; omega

theorem pow_two_pos (j : Nat) : 0 < 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem sumNat_ge_const {f : Nat → Nat} {c : Nat} (m : Nat)
    (h : ∀ k, k < m → c ≤ f k) : m * c ≤ sumNat f m := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    show (m + 1) * c ≤ sumNat f m + f m
    have h1 : (m + 1) * c = m * c + c := by rw [Nat.add_mul, Nat.one_mul]
    have h2 := h m (by omega)
    have h3 := ih (fun k hk => h k (by omega))
    omega

theorem sumNat_split (f : Nat → Nat) (a b : Nat) :
    sumNat f (a + b) = sumNat f a + sumNat (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    show sumNat f (a + b) + f (a + b)
        = sumNat f a + (sumNat (fun i => f (a + i)) b + f (a + b))
    omega

/-- **Deficit telescope.** With scaled deficit
`d k = t k - g k - pen k` (truncated subtraction), target payments
accumulate exactly: `∑ t ≤ ∑ d + ∑ g + ∑ pen`. -/
theorem deficit_telescope (t g pen : Nat → Nat) (K : Nat) :
    sumNat t K
      ≤ sumNat (fun k => t k - g k - pen k) K + sumNat g K + sumNat pen K := by
  induction K with
  | zero => exact Nat.zero_le _
  | succ K ih =>
    show sumNat t K + t K
        ≤ (sumNat (fun k => t k - g k - pen k) K + (t K - g K - pen K))
          + (sumNat g K + g K) + (sumNat pen K + pen K)
    omega

/-- One dyadic meta-block of the harmonic target pays `L / 2`:
for `L = 2^M` and `j < M`, the `2^j` terms `L / (k+1)`,
`2^j ≤ k < 2^(j+1)`, are each at least `2^(M-j-1)`. -/
theorem harmonic_block (M j : Nat) (hj : j < M) :
    2 ^ (M - 1)
      ≤ sumNat (fun i => 2 ^ M / (2 ^ j + i + 1)) (2 ^ j) := by
  have hge : (2 ^ j) * 2 ^ (M - j - 1)
      ≤ sumNat (fun i => 2 ^ M / (2 ^ j + i + 1)) (2 ^ j) := by
    apply sumNat_ge_const
    intro i hi
    -- 2^(M-j-1) * (2^j + i + 1) ≤ 2^(M-j-1) * 2^(j+1) = 2^M
    apply (Nat.le_div_iff_mul_le (k := 2 ^ j + i + 1)
      (by have := pow_two_pos j; omega)).mpr
    have hden : 2 ^ j + i + 1 ≤ 2 ^ (j + 1) := by
      have h1 : (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j := by
        rw [Nat.pow_succ]; omega
      omega
    have hmul : 2 ^ (M - j - 1) * 2 ^ (j + 1) = 2 ^ M := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc 2 ^ (M - j - 1) * (2 ^ j + i + 1)
        ≤ 2 ^ (M - j - 1) * 2 ^ (j + 1) :=
          Nat.mul_le_mul_left _ hden
      _ = 2 ^ M := hmul
  have hprod : (2 ^ j) * 2 ^ (M - j - 1) = 2 ^ (M - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  omega

/-- **Harmonic target sum.** For `L = 2^M` and `m ≤ M`,
`∑_{k < 2^m} L/(k+1) ≥ m · 2^(M-1) = m·(L/2)`: each dyadic
meta-block pays half the scale. This is the `log log n` engine:
with `2^m ≈ log₂ n` blocks, `m ≈ log₂ log₂ n`. -/
theorem harmonic_target_sum (M m : Nat) (hm : m ≤ M) :
    m * 2 ^ (M - 1)
      ≤ sumNat (fun k => 2 ^ M / (k + 1)) (2 ^ m) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have hmM : m < M := by omega
    have ih' := ih (by omega)
    have hsplit : (2 : Nat) ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    rw [hsplit, sumNat_split]
    have hblock := harmonic_block M m hmM
    have hmul : (m + 1) * 2 ^ (M - 1) = m * 2 ^ (M - 1) + 2 ^ (M - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Bounded deficit forces gain (scaled).** If the scaled
cumulative deficit over `2^M` blocks is at most `2^M · E` and the
scaled penalty at most `2^M · P`, then scaled gain is at least
`M · 2^(M-1) - 2^M·(E + P)`. Unscaling (`gₖ ≤ L·sₖ + 1`,
`2^M` blocks): `S(n) ≥ M/2 - E - P - 1`. Conditional on
`sup_n E_{1,C}(n) ≤ E` — the open flip — this is divergence at
rate `½·log₂ log₂ n`. -/
theorem gain_lower_of_bounded_deficit
    (g pen : Nat → Nat) (M E P : Nat)
    (hdef : sumNat (fun k => 2 ^ M / (k + 1) - g k - pen k) (2 ^ M)
      ≤ 2 ^ M * E)
    (hpen : sumNat pen (2 ^ M) ≤ 2 ^ M * P) :
    M * 2 ^ (M - 1) ≤ sumNat g (2 ^ M) + 2 ^ M * (E + P) := by
  have htele := deficit_telescope (fun k => 2 ^ M / (k + 1)) g pen (2 ^ M)
  have hharm := harmonic_target_sum M M (Nat.le_refl M)
  have hmul : 2 ^ M * E + 2 ^ M * P = 2 ^ M * (E + P) := by
    rw [Nat.mul_add]
  omega

/-- Double counting: charges summed block-first or owner-first agree. -/
theorem sumNat_swap (w : Nat → Nat → Nat) (K P : Nat) :
    sumNat (fun k => sumNat (w k) P) K
      = sumNat (fun p => sumNat (fun k => w k p) K) P := by
  induction K with
  | zero =>
    show (0 : Nat) = sumNat (fun p => sumNat (fun k => w k p) 0) P
    induction P with
    | zero => rfl
    | succ P ihp => show (0 : Nat) = sumNat (fun p => sumNat (fun k => w k p) 0) P + 0; omega
  | succ K ih =>
    show sumNat (fun k => sumNat (w k) P) K + sumNat (w K) P
        = sumNat (fun p => sumNat (fun k => w k p) (K + 1)) P
    have hpoint : ∀ p, sumNat (fun k => w k p) (K + 1)
        = sumNat (fun k => w k p) K + w K p := fun p => rfl
    have hsum : sumNat (fun p => sumNat (fun k => w k p) (K + 1)) P
        = sumNat (fun p => sumNat (fun k => w k p) K) P + sumNat (w K) P := by
      have h := sumNat_add (fun p => sumNat (fun k => w k p) K) (w K) P
      rw [← h]
      apply congrArg (fun f => sumNat f P)
      funext p
      exact (hpoint p).symm
    omega

/-- **Reuse-charge bound.** The exact shape a working potential
must take: if every block's scaled deficit is charged to owners
`p < P`, `d k ≤ ∑_{p<P} w k p`, and each owner's *total reuse*
over all blocks is budgeted, `∑_{k<K} w k p ≤ W p`, then total
deficit is at most total owner budget `∑_{p<P} W p`. One-shot
owner mass (`W p = L/p`, charged once) does **not** satisfy the
per-block hypothesis when a blocker is reused across blocks —
summable reuse weights are the missing construction. -/
theorem reuse_charge_bound
    (d W : Nat → Nat) (w : Nat → Nat → Nat) (K P : Nat)
    (hcharge : ∀ k, d k ≤ sumNat (w k) P)
    (hbudget : ∀ p, sumNat (fun k => w k p) K ≤ W p) :
    sumNat d K ≤ sumNat W P := by
  calc sumNat d K
      ≤ sumNat (fun k => sumNat (w k) P) K := sumNat_le hcharge K
    _ = sumNat (fun p => sumNat (fun k => w k p) K) P := sumNat_swap w K P
    _ ≤ sumNat W P := sumNat_le hbudget P

/-- **Blocker localization, earlier-term blocker.** If `p` blocks
`a` via an earlier selected term `ai < a` (so `p ∣ a - ai`, since
`p` divides both offsets `n - a` and `n - ai`), then `p < a`;
in particular a blocker in dyadic block `[x, 2x)` satisfies
`p < 2x`. Reuse charges at block `k` only involve owners
`p < 2^(k+1)`. Sharp: `p = a - 1` occurs (`ai = 1`). -/
theorem blocker_lt_of_earlier {p a ai : Nat} (hai0 : 0 < ai)
    (hai : ai < a) (hpd : p ∣ a - ai) : p < a := by
  have hpos : 0 < a - ai := by omega
  have hle : p ≤ a - ai := Nat.le_of_dvd hpos hpd
  omega

theorem blocker_lt_two_mul {p a x : Nat} (ha : a < 2 * x)
    (hblock : p < a) : p < 2 * x := by omega

/-- **Blocker localization, anchor blocker.** If `p` blocks `a`
via `a₀ = 0` (so `p ∣ n` and `p ∣ n - a`, hence `p ∣ a`), then
`p ≤ a`. Sharp: `p = a` occurs (`n = 6, a = 3, p = 3`, checked
in `check_flip.py`); the strict inequality of the earlier-term case
fails here, which is exactly the anchor shell. -/
theorem anchor_blocker_le {p a : Nat} (ha : 0 < a) (hpd : p ∣ a) :
    p ≤ a :=
  Nat.le_of_dvd ha hpd

/-- **Owner uniqueness.** Two selected offsets are coprime; any
`p > 1` dividing both would divide their gcd. Ownership is spent
once — but blocking reuse is not, and that gap is the flip. -/
theorem owner_unique {p d₁ d₂ : Nat}
    (h₁ : p ∣ d₁) (h₂ : p ∣ d₂) (hcop : Nat.Coprime d₁ d₂) : p = 1 := by
  have h : p ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd h₁ h₂
  rw [hcop] at h
  exact Nat.dvd_one.mp h

#print axioms deficit_telescope
#print axioms harmonic_block
#print axioms harmonic_target_sum
#print axioms gain_lower_of_bounded_deficit
#print axioms sumNat_swap
#print axioms reuse_charge_bound
#print axioms blocker_lt_of_earlier
#print axioms blocker_lt_two_mul
#print axioms anchor_blocker_le
#print axioms owner_unique
