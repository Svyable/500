# Signed residue occupancy for B₃ (held candidate)

**Unverified Lean source.** Finite #41/#241 adapter, not infinite resolution,
not new asymptotic coefficient, not Palomar package, and not a priority claim.

Source base: Svyable/500 main `2bbf229428e6477394284e428104d125ee595a33`. Reuses the native
`GreenB3.IsB3.perm` from research/erdos241-counting-api/GreenLemma16.lean
blob `e39839d681274149d5d6f46e77cb9b2889bb3b4d` (also exact on #501;
#508 remains untouched). Lean v4.36.0 and native counting project's frozen
Mathlib dependency. There is no copied donor code. Mathematical inspiration:
Ignacio Rosales, Iro007/erdos-41-b3-density at
84d74edf9a5ae7a871f933b6c8da5f3a0d9ba220, README pair-window statement;
An-Ping Li, arXiv:1102.1836. The donor repository's license was not found;
this is an independently implemented result.

For integer A in [L,U], select triples a≤b with c distinct from a,b,
label d=c−a−b. B3 implies injectivity of the label map and exclusion of
−A. Conversely, both conditions together imply B3 (overlapping equal
triple sums reduce to a two-sum collision contradicting the negative-label
exclusion; disjoint first/last witnesses violate injectivity).
For residue r mod m and n_s=|{a∈A:a≡s}|, the exact doubled formula is

2G_r + 2|A| n_{−r} =
  Σ_{s,t} n_s n_t n_{r+s+t} + Σ_s n_s n_{r+2s}.

The actual interval capacity is G_r+n_{−r}≤|[L−2U,U−2L]∩r|.
The difference of even and odd counts (doubled) is Δ³−|A|Δ where
Δ=n_even−n_odd. The positive half-open window [0,h) retains the same
residue capacity property. A={1,3,5} (not B3) has three nonnegative
signed labels, including multiplicity: 1,1,3. Every unrefined prefix
budget passes; the odd residue of [0,2) has capacity one and two
genuine triples.

Independent arithmetic reproduced 3,326 B3 subsets of [1,22]
(including empty) and 116,375 residue inequalities and exact ledger
identities for m=2..8 with zero violations, plus signed injectivity,
negative exclusion, parity, and this control. Reproduction script here;
not an independent kernel replay.

This held source is deliberately adjacent to the native counting project,
rather than changing its tracked files and accidentally triggering the broad
counting/Palomar workflows. The approved future selective gate can copy
SignedResidue.lean into a temporary checkout of the existing counting project,
append its root in that temporary lakefile, build the new root against the
existing exact GreenLemma16/CountingAPI, audit named axioms, directly
warning-fatal compile, and independently fresh replay. No external PR or
changes to #501/#508.
