# #45 — Bombieri-Lang, varieties of general type

- **ProofAtlas rank:** 45 (fixed edition, LLM-assessed importance)
- **Tier:** S-claim-kill
- **Label:** `CLAIM` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Positive-dimensional general-type variety over number field: K-rational points not Zariski dense.

## Why juicy

OpenAI 383 strong Bombieri-Lang claim.

## Lean landing

General type + Zariski density quantifiers; positive-dimension scope pin.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Build+Comparator; scope diff vs ProofAtlas.

## Falsifier / kill condition for our route

Zero-dimensional / Campana scope slip.

## Bridge to Sven lanes

Diophantine geometry bridge; Vojta/Zilber-Pink family.
