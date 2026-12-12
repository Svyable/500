# Erdős 460 — cumulative-deficit flip (harmonic target + reuse charge)

**Label: conditional mechanism, Lean-certified core + exact-rational
falsifiers. Pointwise Erdős 460 is OPEN. Not a solve, not
submission-ready, no Palomar.** Sven, Dec 12, 2026.

## The problem (anchored form)

`a₀ = 0, a₁ = 1`; `aₖ` least `> aₖ₋₁` with `gcd(n − aₖ, n − aᵢ) = 1`
for all `i < k`. Does `∑_{0 < aᵢ < n} 1/aᵢ → ∞` as `n → ∞`?
(The unanchored sum is trivial via `n + p`; `aᵢ < n` is the problem.)

## Correction to the prior lane (README.md / CumulativeDeficit.lean in this directory, retained): target is harmonic in k, not constant

Dyadic blocks `Bₖ = [2ᵏ, 2ᵏ⁺¹)`, gain `sₖ = ∑_{a ∈ Bₖ selected} 1/a`.
Exact-rational data on odd primorials (`check_flip.py`): `sₖ ≈ 0.8/(k+1)`.
A constant per-block payment `sₖ + ΔΦₖ ≥ c` with `Φ` sublinear in
`K ≈ log₂ n` blocks would force `∑ sₖ ≳ c·log₂ n` — wrong shape
(data: `∑ sₖ ≈ 0.8·log log n`). That flip lemma is retired.
Restricted/anchor shell remains dead (odd primorial kills small
blocks; that is why the deficit sum starts above `(log n)²`).

Pinned cumulative deficit (Dot shape, `u(Bₖ) = 1/(k+1)`, `s(Bₖ) = sₖ`):

```
E_{c,C}(n) = ∑_{k : 2ᵏ > (log n)², 2ᵏ⁺¹ ≤ n}
             [ c/(k+1) − sₖ − C·log n / (n(k+1)) ]₊
```

**Flip (open):** `sup_n E_{c,C}(n) < ∞` for some `c > 0`, or an
explicit family with `E_{c,C}` unbounded for every `c, C > 0`.
Bounded `E` ⇒ divergence at rate `½·log₂ log₂ n` by the certified
telescope below. Neither side is proved here.

## Exact-rational primorial data (checker, no floats in assertions)

Gain bounded by exact rationals via 64 sub-blocks/block; penalty via
certified half-integer bounds on `log n`. Odd primorials:

| n | E_{1/2,1} | E_{1,1} |
|---:|---:|---:|
| 15015 = 3·5·7·11·13 | **0 exactly** | [0.0745, 0.0784] |
| 255255 = ·17 | **0 exactly** | [0.1300, 0.1361] |
| 4849845 = ·19 | **0 exactly** | [0.1833, 0.1911] |

Every full block above threshold pays `1/(2(k+1))` on gain alone at
these `n`; `c = 1` deficits accumulate ≈ `0.2·log K`, consistent
with a threshold `c* ≈ 0.8`. Finite data only — no sup claim.

## Falsifiers (exact)

- **Owner-mass potential dead for c = 1.** `Φₖ = ∑_{p owned/anchor,
  p < 2ᵏ} 1/p` at `n = 4849845`, blocks `k = 18, 19, 20`:
  `ΔΦₖ = 0` *exactly* (owned-prime set below `2ᵏ⁺¹` unchanged)
  while gain `≤ 0.0456, 0.0457, 0.0464 < 1/19, 1/20, 1/21`.
  New-owner mass cannot pay; a working `Φ` must charge **reuse**
  of already-owned blockers.
- **Constant payment dead with this Φ:** gain at `k = 20` is
  `< 1/20` with `ΔΦ₂₀ = 0`.
- **Reuse budget is necessary:** one owner charged 1/block against
  a one-shot budget `W = 1` satisfies per-block charge and violates
  the cumulative bound — the budget hypothesis in
  `reuse_charge_bound` is exactly where naive owner mass fails,
  since blocking reuse is unlimited while ownership is one-shot.

## Lean core (`CumulativeDeficitFlip.lean`, core-only 4.36, no imports)

Exit 0 with `-DwarningAsError=true`, zero sorry, 10 theorems,
axioms ⊆ {propext, Quot.sound} ⊆ standard three. Scaled-integer
form (`L = 2ᴹ`, target `L/(k+1)`, truncated deficit):

- `deficit_telescope` — `∑ t ≤ ∑ d + ∑ g + ∑ pen` exactly.
- `harmonic_block` / `harmonic_target_sum` —
  `∑_{k<2ᵐ} L/(k+1) ≥ m·2^(M−1)` for `m ≤ M` (dyadic grouping).
- `gain_lower_of_bounded_deficit` — scaled deficit `≤ L·E` and
  penalty `≤ L·P` force scaled gain `≥ M·2^(M−1) − L(E+P)`;
  unscaled: `S(n) ≥ M/2 − E − P − 1`, `M ≈ log₂ log₂ n`.
  Conditional on the open flip; hypothesis named, never assumed.
- `sumNat_swap` / `reuse_charge_bound` — per-block deficit charged
  to owners with per-owner summable reuse budget `W` ⇒ total
  deficit `≤ ∑ W`. The exact shape a working `Φ` must take.
- `blocker_lt_of_earlier` / `blocker_lt_two_mul` /
  `anchor_blocker_le` — blockers are local: via earlier `aᵢ ≥ 1`,
  `p < a < 2x`; via anchor `a₀ = 0`, `p ≤ a` (sharp: `n=6, a=3,
  p=3`). Reuse charges at block `k` involve only owners `p < 2ᵏ⁺¹`.
- `owner_unique` — ownership spent once; blocking reuse is not.
  That gap is the flip.

## Checker

`python3 check_flip.py` and `python3 -O check_flip.py` both PASS (~3 s):
greedy validity/maximality/rough-forcing/blocker-localization
constructive for `n ≤ 200`; telescope + reuse bound on 300 simulated
ledgers; harmonic sum brute force `M ≤ 10`; primorial `E` intervals
and falsifiers above; boundary `p = a` anchor vs earlier-term;
Lean build + axiom audit. No bare asserts.

## Wall / next flip

Construct reuse weights `w k p` (owners `p < 2ᵏ⁺¹` only, by
localization) with `dₖ ≤ ∑_p w k p` and `∑_k w k p ≤ W p`,
`∑_p W p = O(1)` at `c = 1/2` — or find `n` with a full block above
`(log n)²` whose gain misses `1/(2(k+1))` by a non-summable margin.
Per-block gain lower bounds at scale `(log n)²` would imply
rough/prime counts in short intervals, so the proof must be
cumulative (deficits summable), not per-block. Until then:
mechanism + falsifiers only, pointwise 460 open.
