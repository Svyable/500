# Atlas 426 — exact common-complement classification for three-point integer tiles

Independent elementary proof, extending the two-point sector in `novel/426-phase-transport` (PR #23, merged with green CI). The full unrestricted CM T2 proof was independently replayed in PR #19; donor credit remains Jitendra Prajapati. No donor code or theorem is imported here. No claim of priority for classical prime-cardinality tiling facts.

## Exact endpoints

For nonnegative integer gaps a,b, let g = gcd(a,b). A Boolean mask c : Z -> Z with c(t)+c(t-a)+c(t-b)=1 for every signed t exists iff the residues of a/g and b/g modulo 3 are exactly 1 and 2 in either order. The exact set formulation uses the explicit three mutually exclusive membership patterns; hence a true tile has distinct nonzero gaps. The normalization to a tile {0,a,b} incurs no mathematical restriction for ordinary three-point finite subsets of Z, up to translating by the minimum and absorbing that translation into the complement. The Lean statement itself is for normalized gaps, not arbitrary unnormalized Finsets.

For any nonempty set D of pairs of natural gaps (possibly infinite), a shared subset complement for all normalized triples exists iff there is one k such that for each pair its gcd is 3^k times a number not divisible by 3, and its gcd-normalized residues are 1 and 2. Pairwise compatibility is equivalent to global compatibility. One anchor tile compared to every other tile suffices. The witness is the explicit block mask C_k={t | (t/3^k) mod 3 = 0}, with signed Euclidean division.

## Proof spine

1. For an exact binary convolution, the characteristic-three Frobenius identity yields c(t)+c(t-3a)+c(t-3b) = 0 modulo 3. Since all three values are Boolean, they coincide. The proof uses six shifted convolution equations with integer coefficients, not a periodicity hypothesis.
2. Euclidean period descent gives period 3 gcd(a,b). Shift reduction makes the two normalized residues decisive: repeated residues force a repeated translate function to be identically zero, contradicting exact tiling.
3. For two triples sharing a complement, Euclidean descent on the two gcd periods collapses the larger 3-adic level to a forbidden period unless their levels match.
4. A single canonical block complement constructs all tiles at a fixed level, because multiplication by a nonzero residue modulo 3 permutes the two nonzero residues.

The proof covers arbitrary nonempty families, with no finiteness assumption on D or periodicity assumption on the initial complement. It establishes existence/classification, not a complete enumeration of every possible complement. General prime-cardinality and composite-cardinality families are not proved here.

## Verification

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Complete local compilation exit 0; 22 printed axiom reports, each contained in {propext, Classical.choice, Quot.sound}. No sorry or nonstandard axioms. Boundary probes: {0,1,2} tiles, {0,1,3} does not, and {0,1,2} / {0,3,6} cannot share a complement. CI runs the independent module and checks all 22 reports; exact-head CI on this new commit is a separate gate.

Run `bash novel/426-triple-rigidity/check.sh /path/to/pinned/mathlib` with the pinned mathlib cache available.
