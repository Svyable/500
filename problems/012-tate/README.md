# #12 — Tate Conjecture for algebraic cycles

- **ProofAtlas rank:** 12 (fixed edition, LLM-assessed importance)
- **Tier:** A-top-rank
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

l-adic cycle class map surjective onto Galois-invariant cohomology, rational coefficients.

## Why juicy

Rank 12; Hodge sibling.

## Lean landing

Cycle map + Galois invariants pin; rational vs integral split.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Subcase ledger (abelian varieties etc).

## Falsifier / kill condition for our route

Integral counterexample counted against rational target.

## Bridge to Sven lanes

Hodge #3 bridge; located cycles.
