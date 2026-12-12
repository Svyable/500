# Sidon pair-location ownership

**Label: PURE Lean mechanism. Core-only Lean 4.36, exit 0, zero sorry,
standard axioms only. No epsilon, no coefficient, and no bound
improvement is claimed.** The underlying Sidon facts are classical;
the contribution here is the ownership-ledger formulation and its exact
formalization. No priority claim over the classical facts.

Fresh lane, Dec 12, 2026. Does not touch `~/workspace/500`.

## The mechanism

Think of each pair of a Sidon list `A` (length `k`) as *owning a location*:

- every unordered pair (diagonal included) owns its **sum location** `a + b`;
- every strict pair (two distinct positions) owns its **signed-difference
  location** `b - a`.

Ownership is exclusive and the ledgers are exact:

| Result | Statement |
|---|---|
| `sum_owner_unique` | Two ordered pairs `a ≤ b`, `c ≤ d` at the same sum location are the same pair. |
| `diff_owner_unique` | Two strict ordered pairs `a < b`, `c < d` at the same difference location are the same pair (derived from sum ownership on the cross pairs). |
| `pair_located_by_sum_and_diff` | Sum location + difference location determine an ordered pair outright — no Sidon hypothesis needed. |
| `sumLocs_nodup` / `diffLocs_nodup` | Both ledgers are duplicate-free for a duplicate-free Sidon list. Head-vs-tail collisions are impossible in either orientation: each would put the head inside the tail. |
| `ledger_total` | The ledgers own exactly `k^2` locations total: `k(k+1)/2 + k(k-1)/2 = k^2`. |
| `isSidon_iff_sumLocs_nodup` | Ownership is complete: for a duplicate-free list, Sidon ⟺ no sum location is owned twice. |
| `checkSidon_iff` | Decidable checker: `checkSidon A = true ↔ A.Nodup ∧ IsSidon A`. |
| `sumLocs_map_add` / `diffLocs_map_add` / `isSidon_map_add_iff` | Translating by `t` shifts every sum location by `2t`, leaves every difference location fixed, and preserves Sidon. |

Why this framing is useful as a mechanism (not as a bound): any future
argument that needs to charge pairs against locations — counting,
insertion/deletion cost, profile forcing — can cite an exact,
duplicate-free ledger with a known total (`k^2`) and a decidable
membership test, instead of re-deriving injectivity per argument.
What it does **not** do: it does not bound `k` against an ambient
interval, and it proves nothing about any ε-gap. Those would need
separate location-range inputs, deliberately absent here.

## Files

- `SidonPairLocation.lean` — definitions, proofs, and in-file tests
  (positive `[0,1,4,6]`, falsifier `[0,1,2]` colliding at sum location 2,
  boundary `[]`, `[7]`, and rejected `[7,7]`).
- `Axioms.lean` — `#print axioms` for every headline theorem.
- `crosscheck.py` — independent brute-force re-derivation over all 1024
  subsets of `{0..9}` (216 Sidon): ledger sizes, ownership equivalence,
  difference ownership, and translation behaviour. Guards are explicit
  raises, so they survive `python3 -O`.
- `check.sh` — one-command certification (below).
- `lean-toolchain` — pinned `leanprover/lean4:v4.36.0`. No Mathlib, no lakefile
  dependencies: core Lean only.

## Certify

```sh
./check.sh
```

Runs: toolchain print, build with `-DwarningAsError=true`, sorry/admit/axiom
grep, axiom audit (fails on `sorryAx`), and the brute-force cross-check.
Expected tail: `ALL CHECKS PASSED`. Axiom audit output lands in `axioms.txt`;
every headline theorem depends only on a subset of
`propext`, `Classical.choice`, `Quot.sound`.
