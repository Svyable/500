# Rota review packet

The **online theorem** is the lead result. In dimension $p+1$ over any field
of odd prime characteristic $p$, a player can arrange each basis on arrival
even when the opponent adapts every subsequent move. The **offline theorem**
includes $p=2$. Both use each labelled occurrence exactly once. The
[priority audit](https://github.com/Svyable/500/blob/07d50e505adc0e283f6c474f4b917baae7d1e971/PRIORITY.md)
records the closest results and known small ranks. Priority remains unconfirmed.

## Merged proofs

| Change | PR head | Merge on main |
|---|---|---|
| [#31](https://github.com/Svyable/500/pull/31) | [20fa67b](https://github.com/Svyable/500/actions/runs/49153390568) | [2147166](https://github.com/Svyable/500/actions/runs/49177392796) |
| [#40](https://github.com/Svyable/500/pull/40) | [dadd99a](https://github.com/Svyable/500/actions/runs/49158288557) | [66a3ac1](https://github.com/Svyable/500/actions/runs/49177747310) |

Both head and merge pairs passed. The second merge has the first as its
first parent. Its exported proof dependencies cover 21,428 declarations.
All 20 axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`. The merged proof sources contain zero admissions.

## Palomar

Review the [isolated snapshot](https://github.com/Svyable/500/tree/07d50e505adc0e283f6c474f4b917baae7d1e971),
[Challenge](https://github.com/Svyable/500/blob/07d50e505adc0e283f6c474f4b917baae7d1e971/Challenge.lean),
[Solution](https://github.com/Svyable/500/blob/07d50e505adc0e283f6c474f4b917baae7d1e971/Solution.lean),
[author and automation disclosures](https://github.com/Svyable/500/blob/07d50e505adc0e283f6c474f4b917baae7d1e971/formalization.yaml)
and [standalone replay](https://github.com/Svyable/500/actions/runs/49178942966).

The staged commit is `07d50e505adc0e283f6c474f4b917baae7d1e971`.
The standalone replay passed with the default Lean kernel and Lean4Lean
(21,407 declarations in the five-endpoint export). Comparator accepted
both paired declarations with the Lean kernel and con-ron (21,410 declarations
in its separate export). These counts differ from the main build because
each check selects different export roots. Both proof checks returned exit
code zero. The two deliberate Challenge holes are outside the proof closure.

**Hold for the maintainer's licence decision.** This branch is a review copy.
The [proposed Apache-2.0 patch](proposed-apache-2.0.patch) is inert. It would
add the root licence to the isolated Rota tree and update only its README
and metadata. It passed `git apply --check` on that tree. No permission is
inferred from the licence used by another project. Do not merge either
staging branch into main.

After an approved licence is committed, verify that new head and use its
full SHA at [Palomar intake](https://submit.palomar-registry.org/). The repository
is `Svyable/500` and the configuration is `comparator.json` at the snapshot
root. The current unlicensed SHA is unsuitable for registration.

## Formal Conjectures

[Review the proposed description](FC.md) and
[one-file fork diff](https://github.com/Svyable/formal-conjectures/compare/dafc97c41c5b3807281840878d096534769e7876...52de1ef6f9d87acb772264f82af37919cd10e906).
The [exact fork build](https://github.com/Svyable/500/actions/runs/49178200924)
passed on Lean 4.33.1. Its Challenge input at `b0bb108d059664fa697acf0c7d0c578106f44edc`
is byte-identical to the current one. The comparison covers the complete
game and both theorem declarations. Palomar uses Lean 4.36.0. The check
establishes source equality across versions, with each side built under its
own dependencies.

After verifying the registered entry covers both statements,
[link_entry.py](link_entry.py) can print the two `formal_proof` changes for
review. It receives the fork checkout directory and actual Palomar entry URL
as arguments. It writes neither repository and does not submit a PR.

## Reproduce the audit

The commands below assume the merged checkout, standalone checkout and FC
fork are available at the paths named by the shell variables. Use the
[PalomarSubmission source at e54accd](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5)
for the selected local intake checks. The last check reports a missing
licence on this review copy. These local checks cannot perform registry
review.

```sh
python3 compare_port.py "$MERGED" "$SNAPSHOT"
python3 match.py "$SNAPSHOT/Challenge.lean" "$FC/FormalConjectures/Wikipedia/RotaBasisConjecture.lean"
PYTHONPATH="$PALOMAR_SUBMISSION" python3 preflight.py "$SNAPSHOT"
```
