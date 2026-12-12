# #17 — Twin Prime Conjecture

- **ProofAtlas rank:** 17 (fixed edition, LLM-assessed importance)
- **Tier:** B-sven-lane
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Infinitely many prime pairs differing by 2.

## Why juicy

Elementary statement, deep proof; Lean statement trivial, kill hard.

## Lean landing

Nat.Prime infinite pairs statement compiles core/Mathlib.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Bounded-gaps ledger; exact statement + finite checks labelled computational.

## Falsifier / kill condition for our route

Finite search dressed as infinitude.

## Bridge to Sven lanes

Prime gaps; 460/820 analytic core.
