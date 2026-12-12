# #8 — NP versus coNP

- **ProofAtlas rank:** 8 (fixed edition, LLM-assessed importance)
- **Tier:** A-top-rank
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

NP closed under complement; equivalently poly-bounded propositional proof system exists.

## Why juicy

Rank 8; opposing claims flagged.

## Lean landing

Cook-Reckhow proof-system pin.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Claim audit both directions.

## Falsifier / kill condition for our route

Proof system not poly-bounded / not sound-complete.

## Bridge to Sven lanes

Proof complexity; Frege lower bounds #85 family.
