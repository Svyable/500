# Rota over commutative rings

Let R be a nonzero commutative ring and let n ≥ 2. An input consists of n ordered bases of the free module Rⁿ, written as rows of n invertible matrices. Permute the vectors of each basis so that every output column forms a basis. In the online version the adversary chooses each unused site and its basis after seeing earlier placements. Each response is final.

In [RingRota.lean](RingRota.lean), `PrimeRota.Rings.offline_iff` and `online_iff` give the same criterion for their respective games. R must be local and the corresponding game must hold over its residue field. For local R the backward and forward implications work in every rank.

## A fixed obstruction

Take n − 1 standard bases. For a + b = 1 let the remaining basis be the rows of the identity with a two-coordinate block replaced by

```
[ a  −b ]
[ b   1 ]
```

Its determinant is 1. Lean builds it by three elementary shears. In any arrangement the n − 1 standard inputs place their first coordinate vectors in at most n − 1 output columns. In a missed column, the first coordinate of every vector except the exceptional input is zero. Factoring that coordinate out of the determinant forces it to be a unit. Hence a or b must be a unit. This is the local-ring criterion, so any pair of nonunits summing to one defeats even a player with all inputs in advance.

## Transfer and consequences

A surjective ring homomorphism to a field that detects units preserves invertibility in both directions. Lift any field input entry by entry. The `game_map` induction transports each reply with the same permutation, for arbitrary partial histories. Apply this to the residue map.

[RingPrime.lean](RingPrime.lean) assumes only that the prime p is a nonunit in R. In the local case the residue field then has characteristic p. Applying the field proofs from [#31](https://github.com/Svyable/500/pull/31) and [#40](https://github.com/Svyable/500/pull/40) gives the following unconditional tests in dimension p + 1.

| Declaration in PrimeRota.Rings | Prime | Result |
| --- | --- | --- |
| `prime_offline` | all | Offline iff R is local |
| `prime_online` | odd | Online iff R is local |

For example the tests apply to the integers localized at p and to the integers modulo pᵏ for k ≥ 1. The rank-three online case is outside the second theorem. The general equivalences leave the corresponding field questions intact.

## Provenance and verification

The online criterion was proposed in [#58](https://github.com/Svyable/500/pull/58). The fixed input above also proves necessity offline. For related positive results over local rings see Eren Ercan, [Linear saturation for Rota’s basis conjecture in every rank, and two copies in almost every even rank](https://arxiv.org/abs/2612.11180), §2. No priority claim is made.

Run `bash novel/476-prime-successor/check.sh` from the repository root. The script checks the four declarations against the standard axiom list and includes them in kernel and Lean4Lean replay.
