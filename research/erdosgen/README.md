# ErdősGen: proof-carrying composition pilot

Inspired by [Marom and Buehler, FormalGen (arXiv:2611.41809v1)](https://arxiv.org/html/2611.41809v1), applied to mathematical implications rather than physical law models. This is an independently written pilot, not a copy of their implementation.

## Contract

* A port is a type together with an admissibility predicate.
* An edge is a map plus a proof that every admissible input maps to an admissible output.
* `Edge.then` and `Edge.parallel` reuse proofs without solving their components again.
* Impossibility of a target transfers backward along an edge. Existence of a target does **not** transfer backward unless a separate certified lift is supplied.
* `FiniteShadow` composes injective projections and carries their cardinality bound; `exact_maximum` demands both an upper bound and an attaining witness.

## Pilot against Erdős 460

`Example460` gives a reusable spine for pointwise divergence: a lower profile implies divergence of the core, and a uniformly bounded gap transfers divergence between core and full sum in both directions. All premises remain explicit parameters; neither a lower profile nor the actual bounded-gap adapter is proved here. This is **not** a solution of #460.

`registry.json` records exact Lean port expressions, proof declarations and assumptions. `compose.py` is untrusted search by exact port ID; `Generated.lean` contains the result. The pilot generates 3 of 9 ordered edge pairs and Lean checks each. This is a tiny functional test, not a performance claim.

## Discovery loop

1. Import pinned source statements, definition adapters, assumptions, provenance and theorem-level verification receipts; check duplicates by exact mathematical statement.
2. Construct candidate reductions backward from a named open endpoint and forward from verified bounds, keeping common parameters and correlations.
3. Generate composition, mirror/contrapositive, substitution and cross-problem transfer candidates. A new edge exists only after Lean checks its exact contract. No reverse implication is inferred from similarity.
4. Attack each candidate with small counterexamples before proof search. Keep failed seams as negative controls; do not silently weaken a goal to make it compile.
5. Publish only exact statements with a fatal-warning build, standard transitive axioms, independent replay, and a proof/control comparison. An original-problem endpoint needs an explicit source statement adapter. A conditional or finite result is labeled as such.
6. Prioritize complete new endpoints, sharp bounds with witnesses, or true counterexamples; score by remaining unproved seams and reuse, not theorem count.

Next integrations: #650 midpoint/step shadow and donor coverage; #460 endpoint-aware harmonic descent; #278 coverage spectra; #488 rooted conflict-graph repair; Golomb counterexample certificate ports. Each requires its own exact adapter, not just a graph label.
