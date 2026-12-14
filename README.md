# 500 — ProofAtlas Top 500 kill board

Alignment repo for the [ProofAtlas Top 500 Open Math Problems](https://www.proofatlas.ai/open-problems/)
(LLM-assessed importance ranking; edition ranks fixed) against live proof claims,
starting with the OpenAI `openai/math` Dec 12, 2026 batch (docs 382–384, commit `0a7d702`).

**Label discipline:** every entry is `CLAIM` until exact-head build + Comparator +
standard-axiom audit + kernel replay pass. Nothing here is PURE yet. A claim that
would kill a rank is not a kill until certified.

## OpenAI Dec 12 batch → ProofAtlas ranks it would kill if certified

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

## Why this matters to Sven's lanes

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

See `docs/ALIGNMENT.md` and `data/kills.csv`.

## Juiciest subfolders

20 Lean-formalization targets in [`problems/`](problems/README.md): Tier S claim-kills (#7 #9 #22 #45 #51 #69 #129), Tier A top ranks, Tier B Sven lanes. Index: `data/juiciest.csv`; checker: `scripts/check_500.py`; elementary Lean statement core: `problems/lean/ElementaryStatements.lean` (core-only v4.36.0 exit 0, standard axioms; statements OPEN).

## Atlas 460 · Heilbronn triangles

[Eleven points in the unit square](novel/460-heilbronn-11/) has Lean proofs of Goldberg’s
attained 1/27 minimum and local uniqueness, plus a separate integer search over
neighborhoods of a 13 × 19 grid. Global optimality remains open here.

## Atlas 320 · Projective planes

[The ternary obstruction](novel/320-plane12/) excludes an incidence class of
degree-three maximal arcs in order 12. Lean checks the secant argument and
a weighted class-cover obstruction. The general existence question remains open.

## Atlas 476 · Rota’s basis conjecture

[Rank-six completion](novel/476-rota-six/) classifies failures on six
two-block boards and proves a local repair theorem in Lean. Under the
stated independence tests, three rows stay fixed and at most one swap
in a specified fourth row suffices. The general conjecture remains open.

[Rank-three direct sums](novel/476-direct-sums/) gives twelve transversal
partitions with no common block for a sum of two rank-three matroids.
The general construction works for any positive number of rank-three summands.

[Rank-six vector bases](novel/476-three-marks/) proves Rota in Lean
over fields of characteristic other than two and three. The
characteristic-five case uses sixteen signed counts certified on 127
nonterminal states. Over **every** field the proof also covers four
bases adapted to one complete flag and two arbitrary bases, placed
one at a time. The unrestricted cases in characteristics two and
three remain open here. The general matroid conjecture remains open.

## Atlas 15, 17, 43, 86, 391, 428 and 464 · Prime patterns

[Prime windows and prescribed gaps](novel/015-prime-patterns/) proves
the exact cost of adding offsets with specified residue counts and the
sharp packing bound for translates of a 447-point admissible tuple.
The qualitative prime tuple conjecture is equivalent to a uniform
condition allowing a small fraction of failed primality tests.
[Interval capacities](novel/015-prime-patterns/FRONTIER.md) gives an
exact deletion theorem and a 12,173-point pattern with a surplus of 229.
All seven ranked questions remain open here.

[Short prime packings](novel/391-prime-packing/) reduces the qualitative
prime tuple conjecture to approximate hits on one sequence of short
admissible sets. The same sequence works for every target set of
natural numbers. The finite surplus fraction rises to
1,018/43,725. A fixed 1/43 tolerance in these intervals would force
arbitrarily many disjoint violations of #391 by at least two primes.
That tolerance is an open hypothesis.

[Recurrent windows](novel/391-prime-packing/RECURRENCE.md) reduces the
prime-hit test to one sequence of short admissible sets and proves a
uniform deletion bound below 7,677/290,694. At a 1/38 miss rate,
violations by at least 28 primes would recur in Hilbert cubes of every
finite dimension. At 1/39 the excess rises to 224.
The hypothesis and #391 remain open.
