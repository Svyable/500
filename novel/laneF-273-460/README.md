# Lane F — Erdős 273 main bounds + Erdős 460 cumulative deficit

**Verdict: neither problem solved. Labels: exact structural
reductions + Lean-certified core (exit 0, zero sorry, standard
axioms) + exact-rational / exact-recount falsifiers + finite
computation. Not submission-ready, no Palomar, no upstream.**
Sven, Dec 13, 2026. Prior anchors: 273 variant `p ≥ 3` proved in
Svyable/500 PR #10 (head `a67fad70`, modulus 2 essential);
460 cumulative-deficit flip pinned in Svyable/500 PR #2
(head `0287a43e`). This lane attacks the two residuals those PRs
left open and does not claim either main statement.

## 1. Erdős 273 main (`p ≥ 5`): lower/upper bound structure

Question: distinct moduli `p - 1`, primes `p ≥ 5`, covering `ℤ`?
Open. External lower-bound claims (not ours, unrefereed): a prime
`> 56000` is needed (Majchrzak, Zenodo, Dec 6, 2026, computer
certificate, not formalized); `lcm ≥ 8·10^6` claimed in the
erdosproblems forum thread. Nothing here reproves or improves
those; this lane pins the exact structure any bound must use.

### Parity split is an exact equivalence (Lean: `parity_side`,
`parity_reassemble`, `halved_collision`)

All moduli `p - 1` are even. Writing `q = (p-1)/2` (so `2q + 1`
is prime), a covering splits by residue parity into **two
distinct-modulus coverings of `ℤ` by halved moduli `q`**, with
disjoint `q`-sets; conversely two such coverings reassemble.
At most one side uses `q = 2` (`p = 5`); **the other side is a
distinct-modulus covering with every `q ≥ 3`, `2q + 1` prime —
that side is the whole problem.** The `p ≥ 3` variant escapes
exactly here: `q = 1` (`p = 3`, modulus 2) covers a whole parity
class by itself, and PR #10 shows it is essential there.

Pool restrictions (Lean: `pool_mod_three`, `pool_mod_five`,
`not_dvd_two_mul_add_one`): for `q > 1`, `q ≢ 1 (mod 3)`; for
`q > 2`, `q ≢ 2 (mod 5)`; generally `r ∤ 2q + 1` for
`1 < r < 2q + 1`. The exceptions `q = 1, 2` are real
(`pool_exceptions` falsifier): dropping the size hypotheses is
false, and they are exactly the two smallest primes `3, 5`.

### Allocation + overlap budgets (Lean: `allocation_budget`,
`allocation_impossible`, `overlap_budget`, `overlap_identity`)

Each side has density `> 1` (Mirsky–Newman strictness; counting
gives `≥ 1`), so total pool density `∑ 1/q > 2`, and each side's
excess `∑ 1/q - 1` is exactly its overlap budget
`(1/L)∑_x (count(x) - 1)`; points covered at least twice are at
most the excess. Exact-rational table for pool divisors of `L`
(checker-verified):

| L | pool | ∑1/q | balanced partition | excess/side |
|---:|---:|---:|---:|---:|
| 13860 | 34 | 1.9253 | (0.9627, 0.9626) | −0.0374 |
| 27720 | 43 | 2.0873 | (1.0437, 1.0437) | 0.0437 |
| 55440 | 52 | 2.1197 | (1.0599, 1.0598) | 0.0598 |
| 166320 | 71 | 2.1658 | (1.0829, 1.0829) | 0.0829 |
| 332640 | 80 | 2.1860 | (1.0930, 1.0930) | 0.0930 |
| 720720 | 96 | 2.2470 | (1.1235, 1.1235) | 0.1235 |
| 4324320 | 149 | 2.3151 | (1.1575, 1.1575) | 0.1575 |

Consequences: no covering with all halved moduli dividing
`13860` (allocation falsifier, exact); at the first
density-feasible period `27720` the two sides' total overlap
budget is `< 0.088` — a covering there would be near-disjoint on
both sides simultaneously, which is what distortion-sieve /
parity-capacity lower bounds exploit. Density alone is weak
(`∑_{q≤35} 1/q > 2` already); **overlap waste is the
obstruction, not budget.**

### Upper-bound attempt: greedy + anneal falsifier

Joint greedy (both sides, exact recount in checker) at
`L = 332640` leaves uncovered `[34280, 41704]`
(`10.31%`, `12.54%`) despite excess budget `9.30%`/side:
overlap waste is more than double the covering budget.
Simulated annealing from there (exploratory, not in checker)
only reached total uncovered `74240` vs greedy `75984`, badly
imbalanced (`29267 / 44973`). Sequential greedy at larger
periods: uncovered fractions `(10.20%, 12.68%)` at `332640`,
`(9.12%, 13.32%)` at `720720`, `(7.94%, 10.67%)` at `4324320`.
Naive greedy/anneal is dead as an upper-bound route at these
periods; a construction needs structured residues (splitting
lemmas / CRT-designed classes), not search over this pool.

**Next flip (273):** either (lower) a parity-capacity /
distortion bound that beats the `>56000` claim with a checkable
certificate, using the `q ≢ 1 (3)`, `q ≢ 2 (5)` pool
restrictions on the `q ≥ 3` side; or (upper) a structured
two-sided covering — equivalently one `q ≥ 3` side covering
disjoint from a `q = 2` side covering. Exact statement to beat:
both sides density `> 1`, disjoint `q`-sets, `2q + 1` prime.

## 2. Erdős 460: cumulative deficit `E_{c,C}` boundedness vs
same-endpoint unbounded family

Anchored form `a₀ = 0, a₁ = 1`, greedy pairwise-coprime offsets
`n - aᵢ`, `S(n) = ∑_{0<aᵢ<n} 1/aᵢ`. Pointwise divergence open.
Dyadic gain `sₖ = ∑_{a ∈ [2ᵏ,2ᵏ⁺¹) selected} 1/a ≈ 0.8/(k+1)`
(finite data), deficit (PR #2 pin)

```
E_{c,C}(n) = ∑_{2ᵏ > (log n)², 2ᵏ⁺¹ ≤ n}
             [ c/(k+1) − sₖ − C·log n/(n(k+1)) ]₊
```

### Exact dichotomy (Lean: `deficit_telescope`,
`unbounded_of_shortfall`, `gain_of_bounded_deficit`,
`rough_unblocked`, `blocker_le_diff`)

- Bounded `E_{c,C}` for some `c > 0` ⇒ `S(n) ≥ c·log log n − O(1)`
  at the same endpoint `n` — strictly stronger than divergence.
- A same-endpoint family with gain + penalty falling short of
  the harmonic target by an unbounded margin ⇒ `E_{c,C}`
  unbounded for every fixed `c, C` (in particular any family
  with `S(n) = o(log log n)`). The shortfall hypothesis is
  necessary: gain = target gives deficit `0` (checker falsifier).
- Rough offsets (`P⁻(n−a) > a`) are forced: a common prime
  blocker `p` of `n−a, n−a'` (`a' < a`) satisfies `p ≤ a − a'`.
  Boundary sharp: `p = a` via anchor `a' = 0` blocks
  (`n=6, a=3, p=3`); via earlier `a' ≥ 1` it cannot.

### Finite data (checker exact-rational where stated)

- Odd primorials: `E_{1/2,1} = 0` **exactly** at
  `n = 15015, 255255, 4849845` (64-sub-block rational gain bounds
  beat target + penalty bound in every block);
  `E_{1,1} ∈ [0.0711,0.0787], [0.1286,0.1362], [0.1828,0.1911]`;
  `min (k+1)sₖ > 0.68, 0.70, 0.67` respectively.
- Next odd primorial `n = 111546435` (C computation, float):
  `S = 3.157079`, rough `2.908537`, proper `0.248543`,
  `E_{1/2,1} = 0`, `E_{1,1} = 0.231361`,
  `min (k+1)sₖ = 0.6479` at `k = 16`. Rough-only per-block
  `c = 1/2` **fails** there at `k = 12` (rough coefficient
  `0.4907 < 1/2`, total `0.7020`): proper gain pays — a
  rough-only per-block proof is falsified, cumulative is needed.
- Structured falsifier search: 661 values of `n` (all CRT
  assignments of primes `≤ 17` between `n` and `n−1`, primorial
  multiples/shifts, `10⁵ < n < 6·10⁶`, C computation):
  `E_{1/2,1} = 0` for **every** one; smallest block coefficient
  `min (k+1)sₖ = 0.6271` at `n = 958035`. No deficit family
  found; per-block `c ≤ 0.627` is consistent with this sample
  (finite only, no sup claim).

**Next flip (460):** construct reuse weights `w k p`
(owners `p < 2ᵏ⁺¹` only, by blocker localisation) with summable
per-owner budget paying deficit at `c = 1/2` — owner-mass
potentials are already falsified (PR #2) — or exhibit a
same-endpoint family with `S(n) = o(log log n)`, which by
`unbounded_of_shortfall` kills boundedness for every `c, C`.
Per-block lower bounds at scale `(log n)²` would imply
short-interval rough counts, so the proof must be cumulative.

## Verification

`bash check.sh`: grep gate for `sorry/admit/native_decide`,
Lean 4.36 core-only build `-DwarningAsError=true` exit 0,
`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`,
checker PASS under `python3` and `python3 -O` (positive,
falsifier, boundary controls; no bare asserts).
