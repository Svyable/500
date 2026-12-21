# Formal Conjectures review handoff

This is the Svyable working queue, not a registry receipt or a request for upstream review.

| FC PR | Scope | Review gate |
| --- | --- | --- |
| [#10639](https://github.com/google-deepmind/formal-conjectures/pull/10639) | One textbook matching lower bound; the numerical example was removed and the conjectured equality stays open. | The [standalone proof](https://github.com/Svyable/500/pull/219) passed [exact-head Lean replay and the transitive axiom audit](https://github.com/Svyable/500/actions/runs/50562186422). Verify the publication-snapshot root license, run Comparator, and replace the interim link after registry acceptance. |
| [#10636](https://github.com/google-deepmind/formal-conjectures/pull/10636) | Five finite-start API statements, not an exact open-3N threshold or a first failure at 17. | [Standalone package](https://github.com/Svyable/erdos-650/pull/142). Keep the interim fork links distinct from accepted Palomar references. |
| [#10610](https://github.com/google-deepmind/formal-conjectures/pull/10610) | Two finite reductions for sums and differences. | The author already reports shortening the proofs to 45 and 35 lines and posts the exact-head CI run. Wait for maintainer feedback; do not send a duplicate review request. |
| [#10640](https://github.com/google-deepmind/formal-conjectures/pull/10640) | Three-line wording correction. | Existing proof links and lint settings are untouched. |
| [#10905](https://github.com/google-deepmind/formal-conjectures/pull/10905) | Statement-only contribution. | Keep proof attribution to Jitendra Prajapati and leave the category/scope check with reviewers. |

## Suggested status text for #10639

The FC diff now adds one textbook statement, with the long proof and its helpers outside the FC build. The numerical example is removed and the open equality is unchanged. The standalone proof passed Lean replay and transitive axiom checks; Comparator and an accepted Palomar URL are separate gates. Please hold re-review until the accepted link is in place.

## Suggested status text for #10636

The FC diff adds five finite-start API statements, with long proofs supplied externally. The original conjecture and its status are unchanged. This is not a proof of the exact open-3N threshold. The linked Lean source is interim; the standalone Palomar staging PR covers only the finite-start API.
