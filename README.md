# Online Rota in dimension one greater than the characteristic

Let $p$ be an odd prime and let $K$ be any field of characteristic $p$.
An opponent brings $p+1$ ordered bases of $K^{p+1}$, one by one. After
each arrival the player must put that basis into a row, one vector in
each column, before seeing another basis. **There is a strategy that
makes every final column a basis**, even when the opponent chooses
both the next unused row and its basis in response to the play so far.

There is also an offline statement for **every prime**, including two.
Given $p+1$ labelled bases of a common vector space of dimension $p+1$,
one can permute each basis to obtain transversal bases. Repetition of a
vector in different inputs is allowed. Each labelled occurrence is used
exactly once. Both results allow finite and infinite fields.

## What the reader can check

[Challenge.lean](Challenge.lean) imports only Mathlib. It gives the entire
game and two claims in the namespace
`RotaBasisConjecture.rota_basis_conjecture.variants`.

* `online_prime_add_one` starts with no occupied rows. The index set
  `Option (ZMod p)` has $p+1$ elements. Each matrix lists the vectors
  of its basis as rows. For a column $j$, the vector assigned by row $i$
  is the row with label $\sigma_i(j)$. These vectors are the columns of
  the matrix whose determinant is tested. In `PrimeRota.Wins` each
  existential permutation precedes the recursive game. The initial
  identity matrices are overwritten before they can affect the final test.
* `prime_add_one` uses the finite rank and linear independence formulation
  from the [vector-space variant in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/Wikipedia/RotaBasisConjecture.lean).
  Each family has size equal to the positive finite rank, so independence
  makes it a basis. [Rota.lean](Rota.lean) also produces the output bases
  explicitly.

[Solution.lean](Solution.lean) imports the full proofs. The two deliberate
statement holes in the Challenge are absent from the Solution and its
dependencies. [Comparator](comparator.json) compares both claims. The
permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

These claims concern vector spaces in the specified dimensions and
characteristics. They give no computational complexity bound or theorem
for arbitrary matroids. The odd-prime restriction matters in the online
claim. At $p=2$, dimension three over $\mathbb F_4$ is excluded by
[Bollen and Draisma, Theorem 2.3](https://arxiv.org/abs/1312.5953),
since the field contains a primitive cube root of unity.

## Why a second move exists

The usual signed sum over an unmarked square is zero in this characteristic.
Fix the first basis in its given order, change coordinates to make it the
identity, and call the second matrix $B$. For each candidate permutation
of $B$, sum the signed products of column determinants over all completions
with standard bases. A nonzero value lets the player continue. Indeed,
substituting a newly revealed basis scales the sum by its nonzero
determinant. Splitting that sum according to the new permutation leaves at
least one nonzero part. Repeat until no rows remain.
See [Transfer](Transfer.lean), [Freeze](Freeze.lean) and [Strategy](Strategy.lean).

Suppose every candidate fails. Then every sum restricted by prescribing
one, two or three entries in the second row must also vanish. The
[one- and two-entry tests](TwoMoment.lean) force
$B_{xi}(B^{-1})_{ix}=1$ and force the relevant cross ratios to be signs.
For $p\ge5$, three orders of three marked entries yield a linear
combination equal to $12$ times a particular two-position signed count.
The [three tests](Evaluate.lean) force zero, while the
[two-position relations](Conflict.lean) force a nonzero value.
At $p=3$, the factor $12$ vanishes. [OrderFour](OrderFour.lean) and
[MoveFour](MoveFour.lean) enumerate the six squares for the constrained
count and show it is zero in the field, again contradicting the earlier
relations. [EveryOdd](EveryOdd.lean) assembles the strategy.

The offline proof separately contracts marks in three different rows.
[Normal](Normal.lean) and [Diagonal](Diagonal.lean) do the counting over
the integers before reduction. [Contraction](Contraction.lean) identifies
all six pairings and [Projectors](Projectors.lean) applies them to
labelled bases. [Three](Three.lean) supplies rank three by a direct
argument. Detailed calculations appear in the merged
[online](https://github.com/Svyable/500/blob/66a3ac10ec5550137e9a09e5691edcc7ba56f157/novel/476-prime-successor/ONLINE.md)
and [offline](https://github.com/Svyable/500/blob/66a3ac10ec5550137e9a09e5691edcc7ba56f157/novel/476-prime-successor/README.md) proof maps.

## Provenance and review

This snapshot contains the 38 proof modules from the
[merged development](https://github.com/Svyable/500/tree/66a3ac10ec5550137e9a09e5691edcc7ba56f157/novel/476-prime-successor)
including `Transfer`, `Marks` and `Freeze` from the sibling project.
The conversion adds module headers and public imports, expands the board
abbreviation in the game signature and moves axiom reporting into the
check script. The two public declarations are thin specializations of
`PrimeRota.Two.no_lookahead` and `PrimeRota.prime_add_one`.
[PRIORITY.md](PRIORITY.md) distinguishes known cases, the earlier written
three-row argument and the immediate online result. Mathematical priority
remains unconfirmed.

Sven Hardy Benson directed the problem selection and verification requirements.
AI agents contributed substantially to the mathematics, Lean implementation,
testing, source review and preparation of this package. The review is a
self-assessment. No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for source relationships and disclosures.

## Reproduce

Use Lean 4.36.0 with the committed Mathlib manifest. From this snapshot's
root on Linux with Elan, Git, Python 3 and Bubblewrap installed, run

```sh
bash check.sh
bash compare.sh
```

The first script builds the statement and solution separately, treats proof
warnings as errors, checks the axiom lists and replays exported terms through
the Lean kernel and Lean4Lean. The second invokes the toolchain Comparator
with con-ron. A local or CI replay is distinct from Palomar's own review.

## Licence status

Pending the maintainer's licence decision. The metadata records NOASSERTION.
This staging commit cannot be filed with Palomar until it has a root licence
and the matching SPDX identifier. A licence on an isolated snapshot applies
to that snapshot alone.
