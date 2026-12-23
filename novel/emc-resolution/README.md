# Matching number at most two, all ranks

The mathematical resolution and the underlying Lean proof are
[wispiANt's Three disjoint sets and the two extremal families](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three).
See the [informal argument](https://github.com/wispiANt/lean-proofs/blob/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three/informal-proof.md)
and the upstream notes on Bence-Muk and Iarovikova et al. This directory
contributes the transport to arbitrary finite ground sets, integration
with the existing TwoSpares definitions, and the exact accounting identity
at equality. It makes no priority claim for the matching result.

Let S have n elements. For r ≥ 1 let F be any family of r-subsets of S
with no three pairwise disjoint members. The bound and all equality
cases in **TwoSpares.classification** and **TwoSpares.greatest** are

| Range | Maximum | Maximizers |
| --- | --- | --- |
| n < 3r | binom(n,r) | The whole layer |
| n = 3r | binom(3r−1,r) | All sets avoiding one point |
| n ≥ 3r+1 | binom(n,r) − binom(n−2,r) | All sets meeting a fixed pair |

In particular **unrestricted** settles the entire 3r+1 layer. **exact25**
and **maximum25** give 591261 and the equality classification at rank 8.
This treats three forbidden disjoint sets. No conclusion about larger
forbidden matchings is needed or claimed.

## The role of exchanges

The estimates in [Spares.lean](../emc-two-spares/Spares.lean) by themselves
leave an allowance for exchanges. The proof here uses the independent
theorem EMC.sharp. At the critical density, its proof combines shifting,
spectral bounds, signed swaps and a marked pair constraint on the same
indicator to exclude an edge outside the first two centres. The upstream
induction propagates the result and recovers equality before shifting.

An enumeration of S gives an embedding of Fin n into the ambient type.
Mapping subsets along it preserves disjointness and size. The preimage
family has exactly the original cardinality. Testing the preimage against
a filter transports each equality case in both directions.

For any fixed two-star T, counting the union in two ways gives

    |T ∖ F| + |F| = |F ∖ T| + |T|.

Thus **full_recovery** proves |F ∖ T| ≤ |T ∖ F| with no restriction
on exchanges for n ≥ 3r+1 and r ≥ 2. Equality holds precisely when F
itself is a full two-star, possibly with different centres.

## Reproduction

Run `bash check.sh` with elan, curl, GNU coreutils and tar. The script
fetches the pinned sources, checks their digest, obtains the Mathlib
cache, and builds EMC from source using Lean 4.35.0-rc2 and the upstream
manifest. It compiles our two modules on that same pin, checks transitive
axiom reports and runs leanchecker on EMC and both local modules.
The upstream Challenge and Solution wrappers are outside the import path.
The original two-spares project retains its own Lean 4.36.0 check.
