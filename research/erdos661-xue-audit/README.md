# Xue's Erdős 661 refutation — independent comparison handoff (held)

**Status: donor root built in the first selective gate; the adapter failed
at its module-system boundary. The revised legacy adapters are source-only,
not independently replayed, not a new proof, not a Palomar submission,
not an upstream status change.** Longjia Xue
(@Long-jia-x) is the contributor credited by the Goldbach acceptance commit
and [Hexagon 2612.12616v1](https://hexagonmath.org/2612.12616v1). The entry
adapts Liam Price's P89 formalization (99 imported modules) and credits the
other earlier mathematical sources. This wrapper only tests statement fidelity
and independently consumes that external development; the author of the
underlying proof remains Xue and credited contributors.

## Frozen source and exact question

- [Goldbach commit 8903271b625a](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8903271b625a0c6b0948152ea37248092a29ea9c)
  records `Verify L-erdos-p661` (CI job job_004a39f70a115066ac0274a6).
  Its public entry is `Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb`.
  The substantive theorem is `Erdos89.refute_661 : ¬ Cross661.Small`.
- [FC current inspected source 384a0d0e79b0](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/661.lean)
  defines the same minimum over disjoint equal-sized finite planar sets.
  The original question asks whether its minimum is little-o of
  n / sqrt(log n). We compare its **negation**, not the existing positive
  theorem placeholder, not the R4 Lenz variant, not the separate comparison
  with the one-set distinct-distance problem. No FC source or tag is modified.
- Both have Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  All nine shared dependency revisions match; FC alone adds TauCeti.
  Exact source and lock hashes are in `provenance.json`.

`donor-closure.json` lists a topological order and Git blob IDs for all 186
actually reachable donor project modules (87 for 661, 99 P89), audited by
recursive source import traversal at the pinned revision. This covers
171,964 recorded line splits and 6,797,996 Unicode source characters, not a
claim about kernel-verified declarations. All 186 fetched successfully, no
lexical sorry/admit tokens were found, and 184 lack the modern module header.
The imported Mathlib closure is not counted as donor project modules.
The published preprint reports its own independent replay; we have not yet
reproduced it. The first selective gate built the exact donor entry and all
required dependencies, but its modern wrapper could not import a legacy
(non-`module`) donor. See [first gate](https://github.com/Svyable/500/actions/runs/52865242021/job/163656695494). A lexical scan cannot replace the axiom audit.

## Reproducible revised check, not yet run

The mini Lake project pins the external Goldbach package at its actual
`lean` subdirectory, with Mathlib at the same revision. Its expected Lake
manifest is assembled from the donor's actual pinned dependency manifest;
the first gate confirmed the frozen lock/materialization and donor build.
The only proof-source changes in the revised adapters remove `module`,
`public import` modifiers and `@[expose] public section` so that both can
import the unchanged legacy donor. All theorem statements and bodies are
identical. The Challenge stays modern and isolated; this is a compatibility
audit, not an official Comparator intake-ready pair.

- `Xue661Challenge.lean`: Mathlib-only exact unfolded negation, with the one
  deliberate Comparator specification hole. It is **not** a proof and must
  never be imported by the Solution.
- `Xue661Solution.lean`: identical proposition, proved only by invoking
  Xue's named release declaration. `comparator.json` is a proposed
  statement comparison config, not a completed official Comparator run.
- `NativeFC.lean`: imports the actual current FC module and external donor,
  checks the equality of the minima and the exact FC negation twice
  (released entry, then named donor theorem). It does not call the original
  positive theorem, which remains a placeholder.
- `replay.sh`: intended exact sparse donor and FC checkout, source hash checks,
  target-only builds, original donor axiom audits before wrapper checking,
  named wrapper audits and fresh independent kernel
  replay. Run only after compute approval:
  `bash replay.sh --execute` with official Lean 4.36.0 installed.
  The donor imports all Mathlib and the 186-module closure, so the cold build
  may be expensive; no source export, donor archive or copied proof tree is
  committed here. The script preserves an isolated temporary work directory
  and logs. No actual Comparator execution is claimed by this script.

If the native adapter fails because the two definitions are not
definitionally equal or because of a module-system issue, report the exact
failure rather than changing the target. A proof dependency containing
`sorryAx` or any nonstandard axiom is not acceptable. FC's source file
contains unrelated sorry placeholders; they must not enter the new target's
axioms. The fresh native replay must actually pass separately.

## Upstream and registry HOLD

The FC PR search found the open [#7623](https://github.com/google-deepmind/formal-conjectures/pull/7623)
only for the unrelated R4 Lenz construction; the original addition #6801
and balanced-split inequality #7490 are merged, and issue #861 is closed.
No competing main-negative PR was found in those search results as of
2026-12-30. FC's current [proof policy](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/PROOFS.md)
requires an independently checked statement match and a Palomar link for a
new formal_proof annotation. A status-only proposal with bibliographic
citation is distinct; if a Palomar submission is pending, use a tracking
issue and wait rather than duplicate the status PR.

Public Palomar searches for the author, donor repository and #661 were
inconclusive: the registry data API returned HTTP 403 and search found no
indexed matching result. This is not evidence of absence or of a pending
submission. Do not submit, register or claim any authorship on Xue's behalf.

Under the current [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
a thin wrapper must identify the substantive donor repository and exact
commit, and its submitter must be a responsible author/maintainer of that
substantive project or have approval from one. No such approval has been
established. The underlying substantive repository also receives ordinary
module-system and line checks; the 184 legacy reachable modules alone
preclude assuming it is ready. The public Apache-2.0 license is permission
to use and adapt the code, not the required registration authorization.
Accordingly this directory deliberately has no submission formalization.yaml
or declaration of responsibility for Xue's original proof.

The earlier Hasegawa negative answer is conditional in Lean on history,
high-multiplicity and geometry inputs. Its grid upper-bound proof is
unconditional and can be separately credited if ever integrated. The
Juanfran Alcántara written proposal is explicitly unreviewed/unformalized at
its cited source. These are attribution and scope observations, not new
priority claims.
