# #1 — P versus NP

- **ProofAtlas rank:** 1 (fixed edition, LLM-assessed importance)
- **Tier:** A-top-rank
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Every language with poly-time checkable yes-certificates is poly-time solvable.

## Why juicy

Rank 1; statement formalizable, proof not in reach.

## Lean landing

Mathlib TuringMachine / complexity classes; pin deterministic poly time.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Exact statement in Lean + barrier ledger (relativization/natural proofs/algebrization).

## Falsifier / kill condition for our route

Definition of P/NP not equivalent to Clay.

## Bridge to Sven lanes

Oracle-budget / proof-complexity lanes.
