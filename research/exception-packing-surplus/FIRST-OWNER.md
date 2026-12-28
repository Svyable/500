# Actual first-owner conservation in near rough bundles

Consumes the existing exact finite antichain theorem from #636 (00ec9317),
and imports actual `Erdos460.Greedy`, `Rough` and
`ProblemSpec.offset_selected_iff` from Svyable/erdos-460 at
e80f0ac896f7a3b0f05d271de12e54f2cf6032ae (MIT; same Mathlib pin).
No donor source is copied.

## Parity scissors, not an arbitrary owner assignment

If a forced-rough offset b≥2 is the first positive owner of a target d≤5b,
its translate n−b is odd. Prime 2 has already been acquired at the zero
anchor, offset 1 or offset 2. Thus n−d must also be odd; a shared prime p>b
divides the even positive gap d−b≤4b. Since p>b is odd, d−b=2p and
p≤2b. In particular, no actual first-owner child lies at d≤3b.

Each such child is encoded by its unique near prime, so at most three labels
give total rejected reciprocal weight ≤ 1/b. A sufficient height condition is
n−b<(b+1)^4, since four distinct near primes have product at least (b+1)^4.
This local result has no mean or endpoint distribution assumptions.

The actual antichain consumer assigns distinct positive offsets of one
endpoint to fixed-point rough owners and true first-owner children only
in the restricted d≤5b, ≤3-label regime. The arithmetic tariff makes every
root reward dominate its terminal descendants. Using #636 exact_maxima,
the root antichain is optimal and its mass is bounded by the original
ProblemSpec.forcedWeight. These vertices are a **restricted** subset of the
actual greedy scan, not a source-supply assertion. No uniform divergent
mass has been established in this regime.

## Load-bearing label cap

Take b=34, n=19825869467, n−b=6502417·3049,
and d=108,120,156,168. Their gaps are twice 37,43,61,67 respectively.
The owner is forced rough through 34. Each target shares its named prime
with the owner and is coprime to every earlier offset e=0,…,33.
Hence the real earliest owner is b under either initial-zero convention,
and the targets are actually rejected, without evaluating the whole greedy set.
Their total reciprocal mass is 368/12285, exceeding 1/34 by 227/417690;
the ratio is 12512/12285>1. This witness falsifies dropping the three-label
qualification even on a common endpoint and even with exact ownership.

This is not claimed to be the globally smallest counterexample, to settle
the pointwise wall or to bound all selected/proper mass. The remaining spine
is a uniform divergent source of compatible restricted children or a
new tariff controlling the overloaded four-plus-label (and longer-gap)
families at the same endpoint.
