# Proposed exact twelve-point cofactor threshold

**Candidate, not yet a certified theorem:** h(12)=10 for arbitrary twelve-element
sets of natural numbers, including sets containing zero. No exponent or
coordinate bound is imposed. The lower bound uses exact h(11)=9 from the parent
branch. The set {2,4,6,9,12,18,27,36,54,81,162,243} attains ten.

The finite profile ledger is derived from the actual integer-vector problem:
every active coordinate has equally many gaps and levels, so its normalized
rank differences preserve all positive coordinates. The profile catalog has
142 entries. Choose the largest actual profile as the first coordinate; all
other coordinates lie in its catalog prefix. Actual duplicate row fibers
are separated by an additional coordinate. The projected multiplicity
invoice and prefix pruning give a 148-node restricted certificate,
with 142 roots and six second-level nodes, none at depth three.

The independent Python audit checks graph, root coverage, six links, every
single-node deletion and the attainment witness, **not** completeness of the
child enumeration. The Lean checker must establish each node's entire child
search, plus the soundness/actual-model bridge, and compose the final
`twelve_exact` and `twelve_exact_positive` with standard axioms. The hosted
workflow splits the 148 pure nodes into sixteen independent source builds,
compiles the structural bridge separately, then composes and independently
replays the exact final endpoints. Artifacts are produced from source within
the same exact-head run, not taken from an external binary depot.

At staging: local partial kernel checks and several structural modules passed;
the full endpoint is not yet verified. No priority or exact asymptotic claim.
