# Erdős 64 cubic-planar adapter

Conditional interface core (ours); donor theorem **not ours**.

- Donor: Janis Klaise, Hexagon 2612.03434,
  `jklaise/erdos-gyarfas-cubic-planar@1560f08`, Apache-2.0, Lean/Mathlib v4.36.0.
  Donor `cubic_planar`: nonempty finite 3-regular planar graph has a cycle
  of length `2^k`, `k ≥ 2`, where donor `IsPlanar` is rotation-system/Euler;
  topological equivalence not formalized — scope trap named.
- FC `64.lean`: general open statement + minDegree≥4/diameter variants only;
  no cubic-planar variant, no planarity definition.
- Here: donor theorem as explicit hypothesis `DonorCubicPlanar IsPlanar`
  (definition-agnostic), min-degree bridge (3-regular ⇒ degree exactly 3 ⇒
  `3 ≤ degree v`), packaged variant conclusion, length≥4 boundary, and
  falsifiers: empty graph vacuously 3-regular with no cycle (`Nonempty`
  load-bearing); single vertex degree 0, no cycle (regularity load-bearing).
- Label: conditional-on-donor-interface transport, donor credit Klaise.
  General Erdős–Gyárfás open; no novelty ours; no upstream/Palomar action.
- Composition step remaining: instantiate `IsPlanar` with donor definition
  and import donor proof at pin (dependency cost), or FC variant PR — Sven click.
