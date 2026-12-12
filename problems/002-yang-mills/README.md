# #2 — Yang-Mills existence and mass gap

- **ProofAtlas rank:** 2 (fixed edition, LLM-assessed importance)
- **Tier:** A-top-rank
- **Label:** `OPEN` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Nontrivial 4D Yang-Mills QFT for compact simple gauge group, spectrum gap Delta>0 finite.

## Why juicy

Rank 2; OpenAI partial existence claim noted by ProofAtlas, no mass gap.

## Lean landing

Jaffe-Witten axioms pin; existence vs mass-gap split.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Audit partial claim scope; do not count existence as kill.

## Falsifier / kill condition for our route

Component theories disagree / no uniqueness.

## Bridge to Sven lanes

Fracture/QFT token lane; Wiener-Hopf split geometry.
