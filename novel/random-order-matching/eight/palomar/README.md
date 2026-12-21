# Registration staging, not a verified submission

Challenge.lean is a standalone specification using Lean core only.
MatchingSpec.Claim expands to the deterministic inequality over all
five weighted graphs, offline relabelings and uniform orders. Returning an
unavailable vertex is interpreted as skipping. The reversed visible history
determines all past deterministic actions, so this quantifier includes
policies storing private state.

The registration target is a theorem named MatchingSpec.bound of type
MatchingSpec.Claim. There is no such theorem yet. The exact missing step
is to derive Matching.Plays Matching.eight (MatchingSpec.total p) for each
policy p, or a dominating attainable score, from the relabeling and
partition argument in the README. The generator is external. Treating
its output as an unconstrained definition in the Challenge would not
certify the claimed bound.

After that bridge is checked, expose the same standalone definitions
in Challenge and Solution, add the theorem to both, generate Table.lean
with compile.mjs and commit it in the standalone snapshot. Confirm the
snapshot licence and author metadata, select an accepted Mathlib pin,
generate the Lake manifest, validate formalization.yaml against the
current schema and run Comparator and independent replay on that commit.
The draft configuration deliberately targets the uncompressed statement.
No registration or public submission is authorized by this package.
