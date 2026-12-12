# #6 — Existence of one-way functions

- **ProofAtlas rank:** 6 (fixed edition, LLM-assessed importance)
- **Tier:** A-top-rank
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Exists poly-time computable f_n inverted by every PPT algorithm with negligible probability.

## Why juicy

Rank 6; crypto foundation.

## Lean landing

PPT + negligible quantifiers pin.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Statement + reduction ledger (OWF => P!=NP).

## Falsifier / kill condition for our route

Non-uniform inverter / advice slip.

## Bridge to Sven lanes

Oracle-budget token; average-case hardness.
