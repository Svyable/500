# A finite and asymptotic upper bound for monochromatic K₆

For every n ≥ 6 some red-blue coloring of the edges of Kₙ has a
monochromatic six-set fraction strictly below

    0.740687762935215567873272722295767936873802593199 × 2⁻¹⁴.

[Constant_89c.lean](QuenchCerts/Constant_89c.lean) gives the stronger exact
rational upper bound on the limsup, a direct comparison with the
135935/313467 entry on [Tao's page](https://teorth.github.io/optimizationproblems/constants/89c.html)
and the finite theorem. The improvement is small. It comes from the scalar
probability, independently of the [phase obstruction](UPhase.md).
No claim of a new construction, priority or exact value is intended.

## Provenance and proof

The twelve Lean modules adapt G. Du's [Apache-licensed proof](https://github.com/math-optimization-problems/c89c-ramsey-multiplicity-k6/tree/834b98b2b97ec83816a40ba15d0d753ff7e23a72/upper-bound-lean)
based on Aditya Veer Parmar's split of Jacob's construction. See [NOTICE](NOTICE).
We use the lower endpoint of the stationary interval already computed by
verify.py, with numerator 43365011308756315294660538927963841758465082378509
and denominator 10⁵⁰. The proof does not require optimality of this choice.

1. [GraphonDef](QuenchCerts/GraphonDef.lean) takes the minimum over actual
   finite colorings and uses averaging to bound it by the density of a step
   graphon. The six labels are sampled independently, so repetitions count.
2. [Witness89c](QuenchCerts/Witness89c.lean) defines the 2048-block witness.
   [Algebra89c](QuenchCerts/Algebra89c.lean) applies character orthogonality
   in u and keeps exactly the even-degree terms in the split bits.
3. [BaseEval89c](QuenchCerts/BaseEval89c.lean) groups the base sum by
   26 orbits and uses 70 kernel evaluations on 35 two-colored graphs.
   [DeltaEval89c](QuenchCerts/DeltaEval89c.lean) counts the surviving
   perturbation terms via C₄, C₆ and K₂,₄. The numerical inputs, transforms,
   graph evaluations, orbit sums and totals were regenerated. Lean checks
   their identities directly, including the final graphon density.
4. The finite inequality follows before the limsup step. The final
   declarations are QuenchCerts.finite_refined, QuenchCerts.c89c_le_exact,
   QuenchCerts.beats_arifuddin and QuenchCerts.refined_normalized.

The bound uses no external counting assumption. The separate theorem
UPhase.no_saving concerns a lower model whose graphon reduction is written.
Neither that theorem nor the C++ and Python counters are dependencies of
Constant_89c.

## Replay

Use the workflow [c89c-directions.yml](../../.github/workflows/c89c-directions.yml),
job ramsey-bound. With Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH, run
`bash verify-bound.sh` from this directory. It builds the modules, checks
the four axiom reports, requires a one-unit mutation of a Walsh sum to fail
and replays each module with leanchecker.
