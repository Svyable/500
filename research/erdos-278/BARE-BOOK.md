# Erdős #278: exact natural-density formula under local Kraft capacity

Let A be any finite set of positive moduli. Assume for every prime p

    sum_{d∈A, p|d} p^{-v_p(d)} ≤ 1.

Then the maximum natural density of a union of one integer residue class
modulo each d in A is exactly

    sum_{∅≠S⊆A, pairwise coprime} (-1)^{|S|+1}/product(S).

Both the upper bound and attainment are included. The final Lean declaration
is `Erdos278.CapacityNaturalDensity.erdos_278_capacity_class`.
The indexed variant also permits repeated positive moduli and any positive
common period. All integer residues, including negative residues, are covered.

## Book spine

Factor each modulus into prime powers. At a prime p, sort active exponents;
the local Kraft inequality permits pairwise disjoint p-adic residue cylinders.
The sorting and reconstruction are now proved, not supplied as premises.
Combine the disjoint local assignments by CRT. A subfamily has intersection
zero if two moduli share a prime; otherwise its density is the reciprocal of
their product. Inclusion-exclusion gives the formula, and the coordinate
optimizer proves no competing assignment can do better. Periodicity converts
the finite counts into actual natural density, independent of the representative
of each integer residue.

The result is a capacity-class exact theorem, not unrestricted Erdős #278.
The Kraft construction and coprime-disjoint principle are classical; see the
[Schroeder companion](https://michaelschroeder.ai/research/Erdos278/companion).
The natural-density bridge reuses the credited periodicity development in
Spectrum.lean. No mathematical priority claim. AI-assisted.

## Verification

Lean 4.36.0, Mathlib fc4f59e. Eleven new named declarations compiled with
fatal warnings and independently replayed by leanchecker. Standard axioms
only; no admissions. Dedicated exact-head CI checks all eight dependencies.
