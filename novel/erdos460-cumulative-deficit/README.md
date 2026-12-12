# Erdős 460 — cumulative-deficit lane

**Label: conditional mechanism, Lean-certified core. Not a solve of 460,
not submission-ready.** Sven, Dec 12. Fresh lane; flagged
`~/workspace/500` untouched.

## The problem (anchored form)

`a₀ = 0, a₁ = 1`; `aₖ` least `> aₖ₋₁` with `gcd(n − aₖ, n − aᵢ) = 1`
for all `i < k`. Does `∑_{0 < aᵢ < n} 1/aᵢ → ∞` as `n → ∞`?
(The unanchored sum is trivial via `n + p`; the restriction `aᵢ < n`
is the whole problem.)

## Novel mechanism: cumulative deficit over dyadic blocks

Split `a ∈ [1, n)` into dyadic blocks `Bₖ = [2ᵏ, 2ᵏ⁺¹)`. Data
(`check.py`, `n = 5000`): gain per block settles at ≈ 0.08–0.11 and
never obviously dies, but it has **no positive floor** (block
`[4, 8)` at `n = 100` gains exactly 0), so gain alone cannot pay a
per-block constant. The mechanism is to pair gain with a **deficit
potential** `Φₖ` and demand a per-block payment alternative:

> **Flip lemma (open — the one missing ingredient).** There exist a
> potential `Φₖ` (built from owner/rough structure, uniformly in `n`)
> and `c > 0` such that every dyadic block pays
> `gainₖ + (Φₖ₊₁ − Φₖ) ≥ c`, while `Φ` grows sublinearly in the
> number of blocks `K ≈ log₂ n`.

Everything downstream of the flip lemma is certified in
`CumulativeDeficit.lean` (core-only Lean 4.36, no imports, exit 0,
zero sorry, axioms ⊆ {propext, Classical.choice, Quot.sound}):

- `cumulative_deficit_telescope` — payments accumulate exactly:
  `D 0 + m·c ≤ D m + ∑_{k<m} g k`. No block defaults quietly; unpaid
  gain is forced into the deficit ledger.
- `gain_unbounded_of_sublinear_deficit` — sublinear ledger
  (`2·D m ≤ m·c + 2·B`) ⇒ total gain exceeds any bound. This is the
  divergence shape 460 wants, conditional on constructing `D`.
- `deficit_must_grow_of_bounded_gain` — contrapositive obstruction:
  a counterexample family must exhibit linear ledger growth. That is
  a checkable shape, not a vibe.
- `rough_not_blocked_by_earlier` / `rough_not_blocked_by_n` — forcing
  facts a potential must be built from, sharp boundaries: `p ≥ a`
  cannot block via an earlier term `aᵢ ≥ 1` (difference `a − aᵢ` is a
  positive multiple of `p` below `p`); blocking via `a₀ = 0` needs
  strict `p > a` (`n = 6, a = 3, p = 3` really blocks). Hence rough
  `a` (all prime factors of `n − a` exceed `a`) are forced in.
- `owner_unique` — each prime owns at most one selected offset
  (offsets are pairwise coprime). Owner budget is spent once; that
  one-shot budget is what a sublinear potential has to charge against.
- `gainSum_split` — gains compose over concatenated block ranges.

## Dead routes, named

- **Restricted shell dead.** Good/bad restricted sums on their own
  produce no per-block payment alternative; this lane does not revive
  them. Rough mass is used only as forced gain inside blocks
  (at `n = 5000`, rough `f = 2.1506` of `S = 2.6255`, ≈ 82%).
- **Raw harmonic deficit `H − S` is a dead potential.** It grows
  ≈ 0.59 per dyadic block (linear), against gain ≈ 0.105/block
  (`k = 4..11`, `n = 5000`). The checker asserts this falsifier so
  the lane cannot quietly re-adopt it. A working `Φ` must charge
  blocked mass to one-shot owners, not to harmonic mass.

## Checker

`python3 check.py` (also passes under `python3 -O`; no bare asserts):

- Positive: rough ⊆ selected, pairwise-coprime offsets, owner
  uniqueness for all `n ≤ 300`; telescope on 200 simulated ledgers;
  Lean 4.36 build exit 0, 7 axiom reports, standard axioms only,
  no `sorry`/`import` tokens.
- Falsifier: non-paying ledger violates telescope; zero-gain block
  exists; raw deficit linear; weakened `p ≥ a` via `a₀` false.
- Boundary: `p = a, aᵢ ≥ 1` never blocks (brute force); `d = 1`
  (`a = n − 1`) always forced; `n = 3, 4` exact greedy sets.

## Next flip

Construct `Φ`. Candidate shape: charge each blocked `a` in `Bₖ` to
its blocking owner prime `q ∣ n − a`, weighted so each owner's total
charge over all blocks is `O(1/q)`-summable (owner spent once), while
a block with small gain forces enough *new* owner charge to pay `c`.
The two inequalities to prove are exactly the flip lemma's payment
and sublinearity; the telescope then finishes. Until `Φ` exists with
both properties proved, this lane claims mechanism + certified core
only — no coefficient, no divergence, no submission.
