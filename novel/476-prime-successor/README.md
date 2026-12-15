# Rota placements in dimension p + 1

**Online update.** [Winning second placements](SecondGain.md) proves an exact guarantee of nine in rank four over every field of characteristic three. It raises the adaptive guarantee to $(2m^2+2m-2)((m-1)!)^2$ in characteristic $p=2m-1\ge5$. See [the formal statements](CharThree.lean) and [the later-round schedule](Adaptive.md).

For any prime $p$ and **any** field $K$ of characteristic $p$, take $p+1$
labelled bases of one vector space over $K$, each indexed by $\mathrm{Fin}(p+1)$.
One can permute the entries of each row so that every column is a basis.
Vectors may repeat across rows.

The public theorem is [PrimeRota.rota](Rota.lean). The type of the input bases
specifies the dimension. The variables are `[Fact p.Prime]`, `[Field K]`,
`[CharP K p]`, `[AddCommGroup V]` and `[Module K V]`.

```lean
theorem rota (b : Fin (p+1) → Basis (Fin (p+1)) K V) :
    ∃ σ : Fin (p+1) → Equiv.Perm (Fin (p+1)),
    ∃ c : Fin (p+1) → Basis (Fin (p+1)) K V, ∀ j i, c j i = b i (σ i j)
```

[PrimeRota.prime_add_one](Rota.lean) specializes the
[Formal Conjectures vector-space variant](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RotaBasisConjecture.lean)
to this dimension and characteristic. It takes the primality proof explicitly.

```lean
theorem prime_add_one  (prime : p.Prime) (hV : Module.finrank K V = p + 1)
    (B : Fin (p + 1) → Fin (p + 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p + 1) → Equiv.Perm (Fin (p + 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j)
```

[PrimeRota.online](Strategy.lean) strengthens the matrix version for odd primes. Choose any
three sites to reveal together. From those three invertible row matrices
alone, one can place their rows, then place each fresh row irrevocably as it
arrives. The adversary chooses both the next unused index and its invertible
matrix. After $p-2$ such choices every column determinant is nonzero.
Indices in this formulation are $\{\infty\}\cup\mathbb F_p$.

The [no-lookahead extension](ONLINE.md) removes the initial batch for every
odd prime. Its proof starts from the empty board.

[Adaptive vetoes](Adaptive.md) allow forbidden permutations in **every round**
of the same game. In dimension six over characteristic five the player can
start in any order and then face 87, 7, 3, 1 and 0 bans, respectively.

## Proof for odd primes

1. [Circulant](Circulant.lean) and [Sieve](Sieve.lean) evaluate the signed
   count of permutations fixing zero whose differences are bijective.
   Pin a column of the circulant matrix associated to a subset of the
   nonzero residues. Its determinant equals the return count for walks of
   length $p-1$ modulo $p$. Inclusion–exclusion gives $(p-1)!$.
2. [Latin](Latin.lean) and [Fixed](Fixed.lean) reduce the signed count of
   reduced Latin squares modulo $p$ to that sum times the sign of negation.
   This proves the required nonvanishing inside Lean.
3. [Normal](Normal.lean), [Marginals](Marginals.lean) and
   [Diagonal](Diagonal.lean) compute the three marked counts by symmetry
   **over the integers**. This allows the factors of $p$ to cancel before
   reduction. Write $d=((p-1)!)^2$ times the signed reduced count.
4. [Form](Form.lean) expands the actual signed determinant sum in matrix
   units. [Mass](Mass.lean) identifies its diagonal with the marked counts.
   [Derivative](Derivative.lean) slides the same change of frame across
   all three slots and extracts the linear coefficient by evaluating at
   $0,1,2,3$ over the integers. This works also for $p=3$.
5. [Values](Values.lean) and [Contraction](Contraction.lean) show that the
   three-slot tensor is supported on permutations of the three indices.
   Its contraction is $d$ times the identity pairing with coefficient $5$,
   the three transposition pairings with coefficient $-3$ and the two
   cycle pairings with coefficient $2$, summed with multiplicities even
   when indices coincide. No tensor count is assumed.
6. [Projectors](Projectors.lean) applies rank-one label projectors.
   [Score](Score.lean) shows that the resulting scores cannot all vanish.
   Their marginals would force every pair product to be one, hence both
   cycle products to be one, contradicting invertibility. Extract a nonzero
   term and transport the resulting coordinates back to arbitrary bases.

## Characteristic two

[Three](Three.lean) proves the rank-three vector case directly in any
characteristic. Put the first basis in standard coordinates. If no
transversal decomposition exists, the three column normals formed using
each permutation of the second basis are dependent. Expanding these
determinants forces all $2$ by $2$ minors of the second and third bases
to be nonzero. Thus each pair of vectors forbids at most one choice from
the last basis. A failed matching would force a common forbidden column.
Swapping two vectors in the second row contradicts uniqueness of that
forbidden choice. The rank-three case is classical. See also W. Chan,
*An exchange property of matroid*, Discrete Mathematics 146 (1995).

## Replay

From the repository root run `bash novel/476-prime-successor/check.sh`.
The script uses the sibling [three-mark project](../476-three-marks/)
for its pinned Lean 4.36.0 environment and its general determinant transfer,
triangle and freezing lemmas. It compiles in a fresh directory, treats
warnings as errors, checks the axiom lists, replays the modules, then
exports the proof dependencies for the Lean kernel and Lean4Lean.
No rank-six enumeration or external certificate is used.

## Scope and provenance

This completes the [earlier argument in this repository](https://github.com/Svyable/500/blob/5da744804b7e1bab1545c1bc987fb7b620ddb4d5/novel/atlas-finite/RotaMarks.md).
See also [Drisko on Latin squares of order p+1](https://www.sciencedirect.com/science/article/pii/S0001870897916236)
and [Ercan on dimension p in characteristic p](https://arxiv.org/abs/2612.11136).
These are background references. The Lean proof imports neither result.
The theorem concerns vector bases in the stated family. General matroids
and other dimensions or characteristics remain outside its scope.
No priority claim is made.

[Signed flat transitions](SIGNED.md) give a quadratic veto guarantee by decoding three marked slots.

For every flat transition with p ≥ 7 the [two-class argument](SIGNED.md#all-flat-transitions) gives at least 4(p−1) winning second permutations.
