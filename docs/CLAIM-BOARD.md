# Claim board

Alignment repo for the [ProofAtlas Top 500 Open Math Problems](https://www.proofatlas.ai/open-problems/)
(LLM-assessed importance ranking; edition ranks fixed) against live proof claims,
starting with the OpenAI `openai/math` Dec 12, 2026 batch (docs 382–384, commit `0a7d702`).

**Label discipline:** every *external* entry is `CLAIM` until exact-head build +
Comparator + standard-axiom audit + kernel replay pass. A claim that would kill
a rank is not a kill until certified. Merged in-repo results carry their own
exact labels (in the [results ledger](LEDGER.md) and in each folder); `PURE` is used only where stated, with
donor/prior-art credit, and a certified sub-result is not a kill of its parent
rank unless the statements match exactly.

## OpenAI Dec 12 batch → historical claim crosswalk

This table records the initial Dec 12 intake, not a live global solution-status
catalogue. Later independent proofs or registration records require their own
exact statement/provenance audit; no rank is promoted merely by this table.

| Rank | ProofAtlas problem | OpenAI family | Status |
|---:|---|---|---|
| 7 | abc Conjecture (Masser–Oesterlé) | 383 Diophantine: effective abc | CLAIM, statement-faithful, not independently replayed |
| 9 | Extended RH for Dedekind zeta functions | 384 Extended RH | CLAIM; ProofAtlas status stale (Oct partial) |
| 22 | Schanuel's conjecture | 382 Arithmetic tensor geometry | CLAIM (complex + p-adic) |
| 45 | Bombieri–Lang, varieties of general type | 383 strong Bombieri–Lang | CLAIM |
| 51 | Vojta's main height conjecture | 383 effective Vojta | CLAIM |
| 69 | Zilber–Pink unlikely intersections | 383 effective mixed Zilber–Pink | CLAIM |
| 74 | Mumford–Tate for abelian varieties | 382 manuscript only | NOT in Lean scope — do not count |
| 129 | Leopoldt's conjecture | 382 Leopoldt / Gross–Kuz'min | CLAIM |

Also claimed, no direct top-500 rank pinned yet: odd-zeta algebraic independence,
four exponentials, finite-order Hecke / Artin L zeros.

## What a certified claim would unlock here

- **abc (#7) certified ⇒ Erdős 936 quartet unconditional** modulo imported abc
  dependency (Tier0 `AbcAt (1/2)` discharged). Certified reduction, not novel abc.
- **ERH (#9) certified ⇒ RH/GRH hypotheses discharged in principle** for
  explicit-formula / 820 / 855 lanes; analytic glue still owed. 462 RH lane already taken.
- Schanuel / Bombieri–Lang / Vojta / Zilber–Pink: definition/mechanism donors.

## Kill protocol (per rank)

1. Pin exact ProofAtlas statement + OpenAI Comparator statement; diff quantifiers.
2. Exact-head build of the named solution module.
3. Comparator run; `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}.
4. Independent kernel replay; license/attribution check before any import.
5. Only then flip `CLAIM → KILLED` in `data/kills.csv` with commit + evidence links.

See [ALIGNMENT.md](ALIGNMENT.md) and [data/kills.csv](../data/kills.csv).

## Formalization targets

20 Lean-formalization targets in [`problems/`](../problems/README.md): Tier S claim-kills (#7 #9 #22 #45 #51 #69 #129), Tier A top ranks, Tier B Sven lanes. Index: `data/juiciest.csv`; checker: `scripts/check_500.py`; elementary Lean statement core: `problems/lean/ElementaryStatements.lean` (core-only v4.36.0 exit 0, standard axioms; statements OPEN).
