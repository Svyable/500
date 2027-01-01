# 500: Lean proofs and research on open problems

Sven Hardy Benson's working repository for the
[ProofAtlas Top 500 Open Math Problems](https://www.proofatlas.ai/open-problems/):
Lean 4 proofs, exact partial results, and audits of other people's claims.

## Start here

Five Lean theorems to read first. Each folder gives the exact scope, credits and replay steps.

| Result | Lean declaration |
| --- | --- |
| **Quantum codes.** A binary `[[18,4,6]]` stabilizer code has no stabilizer of weight five. Whether the code exists is still open. | [`Quantum18_4_6.no_weight_five`](novel/qec-18-4-6-no-weight-five/) |
| **Rota's basis conjecture.** The rank-six vector case, over every field of characteristic other than two and three. | [`ThreeMarks.away_basis`](novel/476-three-marks/) |
| **Integer tilings.** Fix a size that is not a prime power. Given any finite list of groups, there are integer tiles of that size for which a selection shares a tiling complement of one fixed least period exactly when it lies inside a listed group. | [`Fixed.universality`](novel/404-universality/) |
| **Tiling periods.** An exact description of the least periods shared by a family of tiles, when one tile has prime-power size. | [`Atlas426.Newman.exact_spectrum`](novel/426-period-spectrum/) |
| **Set families.** The Erdős–Kleitman value `e(16,5) = 65116`. The construction is Frankl and Kupavskii's. Priority for the upper bound is not established. | [`KleitmanE165Cert.e16_5`](novel/kleitman-e16-5/) |

- **Browse everything:** the [result index](novel/README.md) groups every folder by subject.
- **Check a proof:** many folders have a `check.sh`, and the GitHub Actions replays are in [.github/workflows](.github/workflows/).
- **Report a problem:** a wrong statement, a gap or earlier work we missed is the most useful thing you can send. [Open an issue](https://github.com/Svyable/500/issues/new).
- **Cite it:** see [CITATION.cff](CITATION.cff), and name the folder and commit you used.

## How claims are labelled

This repository also aligns the ProofAtlas ranking (LLM-assessed importance; edition ranks fixed)
against live proof claims, starting with the OpenAI `openai/math` Dec 12, 2026 batch
(docs 382–384, commit `0a7d702`).

**Label discipline:** every *external* entry is `CLAIM` until exact-head build +
Comparator + standard-axiom audit + kernel replay pass. A claim that would kill
a rank is not a kill until certified. Merged in-repo results carry their own
exact labels (below and in each folder); `PURE` is used only where stated, with
donor/prior-art credit, and a certified sub-result is not a kill of its parent
rank unless the statements match exactly.

## Certified in-repo results (exact labels)

- **Atlas #426 / v36 #404 · Coven–Meyerowitz T2:** `PURE` as *verified
  transport* ([novel/426-coven-meyerowitz/](novel/426-coven-meyerowitz/),
  PRs #138/#167) — donor mathematics and priority are Jitendra Prajapati's;
  no new proof-priority claim. The least-period classification is in
  [novel/426-period-spectrum/](novel/426-period-spectrum/).
- **Erdős–Kleitman `e(13,4) = 7936`:** candidate-novel exact value,
  unconditional Lean (`E13.e13`, zero sorry/native_decide, standard axioms;
  [novel/e13-4-kleitman/](novel/e13-4-kleitman/)). `e(14,4) = 15992` is a
  Lean formalization of the classical Frankl–Kupavskii value, not a new
  exact value ([novel/e14-4-kleitman/](novel/e14-4-kleitman/)).
- **Erdős–Kleitman `e(17,4) = 128888`:** candidate-novel exact value,
  unconditional Lean, standard axioms (PR #173;
  [novel/e17-4-kleitman/](novel/e17-4-kleitman/)). Priority note: the general
  `s=4, n=4k+1` theorem and maximizer classification were subsequently
  Palomar-registered by others (2026-12-20-000087); `e(13,4)`/`e(17,4)` here
  are the earlier independent special cases, and the `e(21,4)` chunk route is
  superseded. `e(18,4) = 258776` is classical
  ([novel/e18-4-kleitman/](novel/e18-4-kleitman/)).
- **Erdős–Kleitman `e(16,5) = 65116`:** exact unconditional Lean
  theorem [`KleitmanE165Cert.e16_5`](novel/kleitman-e16-5/CertFinal.lean) (merged PR #371,
  [exact-head CI](https://github.com/Svyable/500/actions/runs/51122207446);
  [novel/kleitman-e16-5/](novel/kleitman-e16-5/)). The attaining family is
  Frankl–Kupavskii's `P(5,3,4)` (arXiv:1607.06122v2, Definition 3);
  maximality is candidate-novel, priority not established. The old profile-LP
  gap `207` is historical, closed by the shifted-upset dual certificate.
  The [root-only corrected submission snapshot](https://github.com/Svyable/500/pull/579)
  has full definition comparison and three-kernel preflight; this is mechanical
  evidence, not a registry or human-review claim.
- **Binary `[[18,4,6]]` stabilizer codes.** The Lean theorem
  [`Quantum18_4_6.no_weight_five`](https://github.com/Svyable/500/blob/1e33d983d168bac7a94c587b4e5b38d4c31dc0c2/novel/qec-18-4-6-no-weight-five/NoWeightFive.lean#L2929)
  rules out every weight-five stabilizer. The existence of the code remains open.
  Shadow integrality and 531 exact linear certificates give the exclusion using
  qwe-lean and QECLean. See [the proof and credits](novel/qec-18-4-6-no-weight-five/),
  [the axiom audit and kernel replay](https://github.com/Svyable/500/actions/runs/52854771622/job/163621100399)
  and the [standalone arithmetic check](scripts/check_weight_five.py).
  Run `python3 scripts/check_weight_five.py` to verify each leaf and branch
  handoff without a Lean installation. Lean checks the connection to codes.
- **Matching `(r,n,s) = (8,25,3)`, target `591261`:** exact dual certificate
  is computational; Lean `StoredOK` discharge in progress — batches 1–3 landed
  727,570 of 1,915,570 rows (243 chunks through merged PR #364,
  [exact-head CI](https://github.com/Svyable/500/actions/runs/51100853644);
  [novel/339-matching-r8-tail/](novel/339-matching-r8-tail/)). The remaining
  396 chunks and full kernel coefficient-bound assembly are open. Not Lean
  end-to-end; no closure claim.
- **Erdős 713(ii) adapter:** exponent-uniqueness + irrational-exponent bridge
  negating the exact Formal Conjectures `parts.ii` shape from one bipartite
  witness, Lean standard axioms (PR #349;
  [research/erdos-713-adapter/](research/erdos-713-adapter/)).
  Conditional on the donor interface (Kang–Wang–Zhao construction not
  reproved here; no donor license file found in the Dec 22 audit) — not a
  standalone resolution.
- **Erdős 738:** exact Formal Conjectures statement proved as
  transport/composition of the Hodor–Illingworth–Micek–Steiner finite
  Gyárfás–Sumner theorem (Palomar 2026-12-16-000053, donor credit primary;
  [research/erdos-738/](research/erdos-738/), PRs #202/#203). Human referee
  pending; no novelty claim.
- **Erdős 588 mechanism note:** donor proof (tokengr1nder/Epoch) verified by
  replay at pinned commit; mechanism extracted in
  [research/erdos-588-mechanism.md](research/erdos-588-mechanism.md)
  (PR #206). Donor credit; registration unconfirmed.
- **Atlas #476 · Rota rank six (vector case):** Lean proof over fields of
  characteristic other than two and three, including characteristic five
  ([novel/476-three-marks/](novel/476-three-marks/)); unrestricted
  characteristics two and three and the general matroid conjecture remain
  open here.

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

## Formalization targets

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

## License

Original contributions to this repository are licensed under the [Apache License, Version 2.0](LICENSE), unless otherwise indicated. Existing third-party material retains its own license and attribution. See individual source headers and project directories for specific notices.
