# Exact capacity-class independence polynomial

This completes the chain of finite-period results in #403 and #404:
`Erdos278.CapacityFormula.integer_capacity_density_formula` proves an upper
bound against every residue assignment and the existence of an assignment
attaining exactly that bound.

## Statement

Let the coordinate bases p_k > 1 be pairwise coprime, with prime-power
coordinate periods p_k^E_k. Each event i is active on some coordinates,
with positive active exponents e_ki. At each coordinate the active events
are given distinct ranks in a nondecreasing exponent list bounded by E_k.
Suppose the local integer Kraft budget at every coordinate holds:

    sum_(j<n_k) p_k^E_k / p_k^e_kj ≤ p_k^E_k.

The actual integer modulus d_i of event i is the product of its active
coordinate powers. For L = product_k p_k^E_k the exact maximal fraction
of the full period covered by arbitrary integer residue assignments is

    sum_{nonempty S⊆events, pairwise coprime d_i on S}
        (-1)^(|S|+1) / product_{i∈S} d_i.

The theorem gives both the upper bound and an attaining actual integer
residue assignment, with no unformalized CRT premise. Repeated moduli
and empty event lists are allowed. Bases need not be prime; pairwise
coprimality and positivity suffice. Ordered rank data are explicit
inputs, as in #404. This is the stated capacity class, not arbitrary
moduli and not a general resolution of Erdős #278.

## Book spine

1. Local Kraft packing gives one separated assignment at each coordinate.
2. If a nonempty event subfamily has two active events at one coordinate,
   their cylinders are disjoint and its intersection is empty.
3. Otherwise each coordinate is entirely free or imposes exactly one
   residue class. The intersection is equivalent to the dependent
   product of these local intersections, so its size is the product of
   their cardinalities. The mixed products regroup to L / product d_i.
4. Inclusion-exclusion evaluates the exact union. No shared active
   coordinate is equivalent to pairwise coprime integer moduli, since all
   active exponents are positive and bases >1.
5. The product optimizer and CRT bijection of #404 give the same score
   for an actual integer residue assignment, dominating every other
   assignment. Divide by the positive period to obtain the formula over
   rationals, without truncating any division.

## Verification and provenance

Lean 4.36.0, Mathlib fc4f59e. Seventeen named new declarations checked
warning-fatally and independently replayed; standard transitive axioms
only. Including the two green parent PRs, 36 named audits.
Independent exact Python checks: 2,425 capacity families, 26,145 nonempty
subfamilies, 3,860,488 competing assignments, normal and -O. Includes
composite coprime bases and repeated moduli, not only prime bases. The
tests verify each intersection, coprimality iff compatibility and the
signed sum against exhaustive maxima.

The underlying Kraft argument and coprime-disjoint optimum are classical
and linked to [Schroeder's Theorem A](https://michaelschroeder.ai/research/Erdos278/companion).
This contribution is a fully checked capacity-class formula and its
abstract proof spine. No historical novelty or priority claim. AI-assisted.
