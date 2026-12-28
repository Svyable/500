# Repair algebra and read-only planner

**Status:** a formal model of conservative exact-content repairs, not a Git implementation or
semantic merge proof. The Lean theory proves the conditions for combining finite write footprints
on path-to-optional-identity maps, preserving reviewed writes and untouched main paths, compatible
batch order independence, canonical sorted import-name regeneration, and stale compare-and-swap
rejection. No hash collision-resistance, transaction atomicity, or Lean semantic validity follows.

## Why this exists

MathEconLib's native generated import check uses `lake exe mk_all --lib ... --git --check`
through `scripts/update-imports.sh`. A merge can be textually valid and nevertheless fail that
check after inserting relative to a predecessor whose neighbors changed. This non-competing,
opt-in read-only planner treats generated imports as a collection of names; it does not replace
Git, mk_all, review, exact-head CI, or the proof-integrity checker.

`receipts.json` records partial public observations (exact Git blob identities and import-name
inventories) for three successful repair paths. Null is observed absence, not unknown content.
The names dictionary is lexicographically sorted and compactly encoded by index. No proof source
is reproduced. The planner checks the supplied scope only, never claims completeness, and is
not an implementation-refinement proof of the Lean code.

| Case | Original head | Repaired head | Preserved content |
|---|---|---|---|
| [MEL #1365](https://github.com/matheconlib/matheconlib/pull/1365) | b5ef86ef | aedbea7f | ForecastFunding blob unchanged |
| [MEL #985](https://github.com/matheconlib/matheconlib/pull/985) | 5e8e1cc8 | c235c6f0 | Four annuity source/example/test blobs unchanged |
| [MEL #418](https://github.com/matheconlib/matheconlib/pull/418) | a32da056 | b3b41c09 | LATE source/test blobs unchanged; README reviewed blob retained |

Annuity intermediate `7a076fa1` contained all expected imports but placed Decision imports before
ContractTheory.RedundantSignal. [Actual failed native import check](https://github.com/matheconlib/matheconlib/actions/runs/52209211118).
The final canonical sequence contains exactly the same names. This is the detected failure,
not a hypothetical reviewer-time saving.

## Run the opt-in validator

No network, Git command, mutation, or execution of repository content is performed:

```sh
cd research/repair-algebra
python3 repair_plan.py receipts.json --case 985 \
  --observed-head 5e8e1cc8cd0d529571b755de6fc16aaccc13ae10 \
  --observed-main 79435619d1ab3383d2ae74f86cfad4b019225113
python3 -m unittest -v
lake build -- -DwarningAsError=true
```

Input accepts a partial snapshot scope, known-absent paths as null, and observed exact head/main
identities. Differences in either revision reject publication proposal. The output contains
sorted conflicts, exact-content proposals, protected byte identity receipts, generated name
candidates and specific out-of-order adjacent names. Import removals are outside the add-only
union theorem. Curated example imports and ordinary overlaps need manual review; the tool
does not produce replacement files or modify branches. For actual publishing, use the native
generator, review the actual diff, run exact-head CI and perform a fresh authorized CAS.

Potential downstream users: MathEconLib reviewers and Bo Cowgill (generated import and
repair review, e.g. #1615/#1620); FC's [replay-only refresh roadmap #4394](https://github.com/google-deepmind/formal-conjectures/issues/4394).
No claim that either has accepted or currently uses this planner.

## Related prior art and limits

* Sousa et al., [Verified Three-Way Program Merge](https://www.cs.utexas.edu/~isil/verified-merge.pdf):
  semantic conflict freedom is much stronger than the exact-content model here.
* Preguiça, Baquero and Shapiro, [Conflict-free Replicated Data Types (2018)](https://arxiv.org/abs/1805.06358):
  commutativity/convergence of concurrent operations. Here edits must be compatible; no general CRDT.
* Reference implementation and fixture tests are independently checked, not formally extracted from
  Lean. Conventional content hashes serve as observed identifiers only.
* No historical novelty claim, no CI shortcut, and no arbitrary automatic semantic or textual merge.
