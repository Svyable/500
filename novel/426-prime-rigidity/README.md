# Atlas 426 — prime-cardinality tiling and common-complement rigidity

An independent Mathlib-only development extending the two-point and three-point sector to every prime cardinality. The classical individual prime-power tile classification is due to D. Newman, J. Number Theory 9 (1977), 107–111; see Coven–Meyerowitz, [Tiling the Integers with Translates of One Finite Set](https://www.sciencedirect.com/science/article/pii/S0021869398976281) and Hu, Wang, Wang, Zhu, [Tilings of integer sets of prime-power cardinality](https://arxiv.org/abs/2611.22849). No priority or novelty claim for the classical mathematics or these family consequences is made. The original full T2 necessity proof was independently replayed in PR #19, with donor credit to Jitendra Prajapati; it is not imported or relied on here.

## Theorems

* `prime_difference_period`: for any finite signed integer tile A with cardinality prime p and Boolean complement c, every p(a-b), a,b in A, is a period of c. No periodicity assumption.
* `prime_stride_period`: for normalized finite A of naturals containing zero, every Boolean complement has period p*g, where g is gcd of all elements of A.
* `prime_set_tile_iff`: a normalized p-element A tiles Z by unique representations iff the elements of A/g occupy distinct residues modulo p, hence form a complete residue system. This is the literal set-complement formulation.
* `common_prime_set_family_iff`: for any nonempty (possibly infinite) family of normalized p-element tiles, a single common subset complement exists iff every tile has the complete-residue condition and all gcds share a p-adic level k. A universal witness is C={t : Z | (t/p^k) mod p = 0}, with signed Euclidean division.
* `pairwise_prime_family_iff`: in the equivalent Boolean convolution formulation, pairwise common-complement compatibility is equivalent to global compatibility. An anchor tile suffices. This is for the same prime cardinality p across the entire family.

## Proof mechanism

Let T be the sum of the commuting shift endomorphisms corresponding to the tile in End_(ZMod p)(Z -> ZMod p). Exact convolution gives T c=1; since the tile has p elements, T 1=0. Consequently T^p c=0. The characteristic-p binomial identity for commuting endomorphisms, and induction on the tile, identify T^p with the sum of p-dilated shifts. A sum of p Boolean integers divisible by p is 0 or p. All the shifted complement values therefore coincide. This proves the period assertion without a cyclic quotient or periodicity premise.

Euclidean descent combines periods to p*g. Repeated normalized residues would make two distinct translates identical and force the Boolean complement to vanish identically, contradicting the cover. Conversely, the complete residue system constructs a block complement by quotient and remainder. For a common complement to two tiles, two different p-adic levels would collapse the larger tile's stride period to its stride, which is impossible by exact covering and p>1. Multiplication by a nonzero residue modulo p transports the complete residue system to the shared level; one explicit block complement works for every tile.

## Evidence and scope

Local compilation on Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 exited 0, with 21 explicit audited declarations and only propext, Classical.choice, Quot.sound (or subsets), no sorry. The workflow repeats the source check on pinned Mathlib with the explicit axiom allowlist. New exact-head CI is a separate gate. Normalization is part of the family statement (translating tiles independently preserves existence of a shared complement); no generalized composite-cardinality claim. Prime powers of exponent greater than one, or families of mixed cardinality, require separate theorems.

Run `bash novel/426-prime-rigidity/check.sh /path/to/pinned/mathlib`.
