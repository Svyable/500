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

For example the tests apply to the integers localized at p and to the integers modulo pᵏ for k ≥ 1. The rank-three online case has a separate sharp criterion below. The general equivalences leave the corresponding field questions intact.

## Provenance and verification

The online criterion was proposed in [#58](https://github.com/Svyable/500/pull/58). The fixed input above also proves necessity offline. For related positive results over local rings see Eren Ercan, [Linear saturation for Rota’s basis conjecture in every rank, and two copies in almost every even rank](https://arxiv.org/abs/2612.11180), §2. No priority claim is made.

Run `bash novel/476-prime-successor/check.sh` from the repository root. The script checks the four declarations against the standard axiom list and includes them in kernel and Lean4Lean replay.

## Rank three and a second-round veto

[The field argument](Cubes.lean) follows Bollen and Draisma, [An online version of Rota's basis conjecture](https://research.tue.nl/files/3864970/570725878884729.pdf), §4. Cubing must be injective. A nontrivial cube root gives a Fourier basis and a final basis chosen after the second placement. Conversely if every matrix of normals is singular, the three even determinant products coincide, as do the three odd ones. Multiplying each triple gives the same product of all nine entries. Injectivity of cubing would force determinant zero.

There is extra freedom. Starting with an invertible matrix of normals, at least one of the two cyclic shifts of the second placement works too. Otherwise the two product equalities force the original matrix of normals to be singular. These two safe placements disagree in every column.

[The ring theorems](VetoThree.lean) apply to every nonzero commutative ring.

* `rank3_online` characterizes online play by locality and injectivity of cubing **in the residue field**.
* `rank3_veto` proves equivalence with the following stronger requirement. Keep the first basis in order. After seeing both bases and a forbidden pair (column, second vector), choose the second permutation immediately, avoiding the pair. It must work for every third basis, with a final permutation chosen on seeing that basis.
* `two_cells` certifies sharpness for this requirement. With standard bases, banning the two off-diagonal entries in column zero forces repetition there.

For example the residue fields of the integers modulo 4 and modulo 7 give opposite outcomes. Cubing fixes both elements of the first residue field, while 1 and 2 have the same cube in the second. No claim of mathematical priority is made.

## Exact cost of deferring the second placement

In [Threshold.lean](Threshold.lean) the player keeps the first basis in order. After seeing the second basis, announce a set of at most n permutations of it. The adversary sees that set and supplies the last basis. The player then chooses one of the announced permutations and any permutation of the last basis.

For every nonzero commutative ring, `PrimeRota.Rings.menu_iff` gives the exact threshold. Use `rank3_online` to read the condition on the residue field.

| Ring | Minimum menu size |
| --- | --- |
| Local, cubing injective on the residue field | 1 |
| Local, cubing noninjective on the residue field | 4 |
| Nonlocal | No winning menu |

**Upper bound.** [Menu.lean](Menu.lean) gives a dichotomy for each pair of bases over a local ring. Either immediate play can survive any single forbidden vector-column pair, or every four distinct permutations contain a response for each last basis. The four permutations avoiding a specified pair therefore suffice in all cases. In particular, `offline_veto_iff` gives the sharp offline one-cell guarantee over all local rings.

[Flexible.lean](Flexible.lean) proves the counting step. If every matrix of normals is singular, the normalized second basis has all entries and all two-by-two minors nonzero. For a failed placement, the matching obstruction must be a vector in the third basis annihilated by all three normals. Distinct failed placements require distinct such vectors. There are only three.

**Lower bound.** [Arc.lean](Arc.lean) uses the Fourier second basis from the rank-three obstruction of Bollen and Draisma. For a nontrivial cube root w, the six placements have blocking vectors (x,y,1) with x and y cube roots of unity and xy different from one. Every three form a basis. The proof checks all twenty minors over an arbitrary field using w³ = 1 and w ≠ 1. The adversary can therefore block any menu of size at most three with a single third basis. Reduction to the residue field transports a proposed smaller ring menu to an impossible field menu.

These statements concern rank three. No claim of priority is made for the menu variant.
