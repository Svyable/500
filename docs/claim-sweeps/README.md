# Svyable claim sweep: review inbox (pilot)

Purpose: preserve new, inspectable leads and identify competing work before spending proof effort. This is an evidence inbox, not a solved-conjecture catalogue. Existing frontier/registry/FC watches supply leads; do not duplicate their crawling.

For each dated sweep, group records by stable mathematical target and exact claim scope, not by title, rank, PR number, or confidence. Treat a PR and its merge commit as two receipts for the same claim; map notation aliases to the same target when the definitions match. Preserve different claims about one target separately (e.g. finite reduction, upper bound, full resolution).

Evidence categories:
- `unverified_lead`: an assertion not yet checked against its source.
- `source_checked_statement`: actual statement/category/cited source read; not an executed proof.
- `source_checked_proof`: actual proof body and exact scope read; external replay/axioms not independently verified.
- `reported_computation`: claimed bounded computation; distinguish verified test cases and the full requested range.
- `registry_reported`: a specific registry entry or publication is reported; distinguish inaccessible direct record from checked record.
- `kernel_verified_exact`: exact immutable source, matching statement, warning-fatal build, standard-only transitive axioms and independent replay receipts actually inspected; no promotion from a CI badge, classifier probability or metadata alone.
- `prior_literature`: explicitly mark known mathematical results; formalizing a classical proof is not new mathematics.

Each row records target, claim type, precise scope/quantifiers, source and pin, evidence category, relevant other sources, attribution, review action and independent verification gate. Multiple evidence categories can apply. The first pass intentionally never changes a conjecture's declared status, source file, grade, or registration state.

Open at most one narrow draft review PR per new material daily batch; if a review PR is still held, append a date only after verifying a genuinely new, deduplicated finding. No PR for unchanged results. The user/reviewer decides whether to keep, reject, or promote a row after examining primary sources. Merging an inbox document is not mathematical verification. Never update solved tags, publish to Palomar, or open upstream code automatically via this sweep. Never copy source proofs without checking license and attribution. No novelty or authorship claim unless separately established.

Inspiration: [ConjectureHub sweep #261](https://github.com/zsophiaaa/conjecturehub/pull/261), 26 December 2026. The Svyable pilot goes one step further by source-checking scope and deduplicating exact claims, not just classifying assertions.