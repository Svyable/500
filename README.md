# 500 · Machine-checked progress on open problems

[![verify](https://github.com/Svyable/500/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Svyable/500/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4-blue)](https://lean-lang.org)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)

Lean 4 proofs, exact certificates and documented dead ends on problems from the
[ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/) and the
[Erdős problems](https://www.erdosproblems.com/). Each result says exactly what is proved,
who deserves credit, and what is still open.

[Results](#selected-results) · [Check one yourself](#check-one-yourself) · [All folders](novel/) · [Subject index](novel/README.md) · [Full ledger](docs/LEDGER.md) · [Claim board](docs/CLAIM-BOARD.md)

## Selected results

"Candidate-new" means that our search found no earlier source. It does not establish
priority, and no independent specialist has refereed these results.

### Families with no *s* pairwise disjoint sets

Let `e(n,s)` be the largest size of a family of subsets of an `n`-element set with no `s`
pairwise disjoint members. This is a question of Erdős and Kleitman.

| Value | Lean theorem | Status |
| --- | --- | --- |
| `e(13,4) = 7936` | [`E13.e13`](novel/e13-4-kleitman/E13.lean) | Candidate-new when proved. A general theorem covering it was later registered by others. |
| `e(17,4) = 128888` | [`E17.e17`](novel/e17-4-kleitman/E17Main.lean) | Same as above. |
| `e(16,5) = 65116` | [`KleitmanE165Cert.e16_5`](novel/kleitman-e16-5/CertFinal.lean) | Candidate-new upper bound. The family attaining it is Frankl and Kupavskii's. |
| `e(21,5) = 2092585` | [`K21.e21_5`](novel/kleitman-e21-5/) | With uniqueness of the extremal families. Priority not established. |
| `e(26,5) = 67058096` | [`K26.e26_5`](novel/kleitman-e26-5/) | With uniqueness of the extremal families. Priority not established. |

### Other theorems

| Result | Where | What remains open |
| --- | --- | --- |
| **Quantum codes.** A binary `[[18,4,6]]` stabilizer code has no stabilizer of weight five. | [Proof and credits](novel/qec-18-4-6-no-weight-five/) | Whether such a code exists. |
| **Rota's basis conjecture, rank six.** True for vector bases over every field of characteristic other than two and three. | [Proof](novel/476-three-marks/) | Characteristics two and three, and general matroids. |
| **Integer tilings.** For any size `N > 1` that is not a prime power, sets of `N` integers can realize any prescribed pattern of which groups share a tiling complement of one exact period. | [Proof](novel/404-universality/) | Broader tiling conjectures. Priority not established. |
| **Golomb rulers.** Any set size that guarantees a ten-mark ruler is at least 58. | [Proof](research/golomb57/) and [standalone package](novel/golomb58/) | The exact value. Builds on Tyler B. Hughes's checker and his bound of 57. |
| **Heilbronn triangles.** Goldberg's eleven-point configuration attains 1/27 and is locally unique. | [Proof](novel/460-heilbronn-11/) | Global optimality. |

### Replays and formalizations of other people's theorems

The mathematics and priority here belong to the cited authors.

- [Coven–Meyerowitz T2](novel/426-coven-meyerowitz/): verified transport of Jitendra Prajapati's proof.
- [Erdős 738](research/erdos-738/): composed from the finite theorem of Hodor, Illingworth, Micek and Steiner.
- [Rota's conjecture for paving matroids](novel/476-paving/): formalization of Geelen and Humphries.
- [Rotkiewicz's theorem](novel/rotkiewicz-mersenne/) on squarefree Mersenne numbers and non-Wieferich primes.

The [ledger](docs/LEDGER.md) has the full labels, pull requests, CI receipts and conditional
results. Browse [`novel/`](novel/) and [`research/`](research/) for everything else, including negative results.

## Check one yourself

**Without Lean, in under a second.** This checks the arithmetic certificate behind the
quantum code result. It also confirms that two deliberately damaged certificates are rejected.

```bash
git clone --depth 1 https://github.com/Svyable/500 && cd 500
python3 scripts/check_weight_five.py
```

**With Lean.** The `e(13,4)` proof is one file and does not need Mathlib. Install
[elan](https://github.com/leanprover/elan), then run:

```bash
cd novel/e13-4-kleitman
lean +leanprover/lean4:v4.36.0 -o E13.olean E13.lean
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 leanchecker E13
```

The first command reports only the axioms `propext`, `Classical.choice` and
`Quot.sound`. The second replays the compiled proof through the kernel.
Allow about 8 GB of free memory. Other folders have their own instructions.

## What counts as proved

1. The Lean statement is compared with the source statement, quantifier by quantifier.
2. The proof builds from the exact commit, with no `sorry` and no `native_decide`.
3. It depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
4. The compiled proof passes an independent kernel replay.
5. Prior work is credited, and a special case is never presented as the full problem.

Files named `Challenge.lean` contain `sorry` on purpose. They hold only the statement, so
that a checker can compare it with the finished proof.

## Find your way around

| Path | Contents |
| --- | --- |
| [`novel/`](novel/) | Results, partial results and recorded obstructions |
| [`research/`](research/) | Work in progress, adapters and replays |
| [`problems/`](problems/README.md) | Lean statements of 20 target problems, all open here |
| [`docs/SVYABLE-LEAN-PLAYBOOK.md`](docs/SVYABLE-LEAN-PLAYBOOK.md) | Proof and verification methods |
| [`docs/CLAIM-BOARD.md`](docs/CLAIM-BOARD.md) | Outside proof claims matched to ProofAtlas ranks |

## Corrections and contributions

The most useful things you can send are an earlier source for a candidate-new result, a
mismatch between a Lean statement and its source, or a failed replay.
[Open an issue](https://github.com/Svyable/500/issues) with the folder and commit.

## Cite

Use [CITATION.cff](CITATION.cff) together with the commit you checked. For a replay or
formalization, cite the original authors too.

Much of this work was produced with AI assistance under Sven Hardy Benson's direction.
Folder READMEs give specifics.

## License

Original contributions are licensed under the [Apache License, Version 2.0](LICENSE), unless
otherwise indicated. Third-party material keeps its own license and attribution. See source
headers and project directories for specific notices.
