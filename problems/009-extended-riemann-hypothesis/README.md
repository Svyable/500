# #9 — Extended RH for Dedekind zeta functions

- **ProofAtlas rank:** 9 (fixed edition, LLM-assessed importance)
- **Tier:** S-claim-kill
- **Label:** `CLAIM` — not PURE, not killed, until exact-head build + Comparator + standard-axiom audit + kernel replay.
- **Source:** https://www.proofatlas.ai/open-problems/

## Exact target (own-words pin; diff against source before any claim)

Every number field K, every zero of Dedekind zeta_K in 0<Re(s)<1 has Re(s)=1/2 (K=Q gives RH).

## Why juicy

OpenAI 384 ERH claim; ProofAtlas #9 status stale Oct partial.

## Lean landing

Mathlib RiemannHypothesis + IsDedekindZeta analytic-continuation quantifier; vacuity audit first.

Landing shape: fresh branch, `research/` module, pinned toolchain, build exit 0
`-DwarningAsError`, zero sorry/admit/native_decide, `#print axioms` subset of
{propext, Classical.choice, Quot.sound}, positive/falsifier/boundary checker
controls passing `python3` and `python3 -O`. No merge/Palomar/upstream without
Sven's per-action yes. Clone inherits plan, never status.

## Flip lemma / next gate

Build ERH module + Comparator + kernel replay.

## Falsifier / kill condition for our route

Continuation quantifier vacuous/junk-value mismatch.

## Bridge to Sven lanes

RH/GRH hypotheses discharged in principle for explicit-formula/820/855; glue still owed.
