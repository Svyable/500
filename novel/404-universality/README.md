# Fixed-size universality for integer tilings

Fix an integer N > 1 that is not a prime power. List any groups of a finite set of vertices. There are distinct N-element sets of integers, one per vertex, and one positive P for the entire list. A nonempty selection admits a **single common tiling complement with least period P** exactly when some listed group contains it. All the sets tile with Nℤ.

For instance at N = 6 the two groups {1,2} and {2,3} permit those pairs and every singleton but exclude {1,3} and the triple. Listing all one-vertex deletions gives arbitrarily large minimal obstructions. Listing the maximal faces realizes any finite simplicial complex. P may depend on the input and the complement may change between selections.

## Exact formal claim

The endpoint is `Fixed.universality` in `Solution.lean`. It takes only N > 1, the negation of the elementary prime-power predicate, a vertex count and a list of predicates on that finite type. There are no arithmetic certificates or supplied tilings in its hypotheses.

* `Cardinality` gives an injective enumeration by Fin N with exactly the given image.
* `Tiles` requires a unique tile summand for each integer. Its remainder is the unique complement summand.
* `Least` requires that all signed periods are exactly the multiples of P.
* `Face` tests containment in a listed group. The empty selection is omitted because it always works with Pℤ, even for an empty input list. Distinctness is literal set inequality. Translates may count separately.

## Proof guide

1. **Arithmetic.** Strip the highest power of a prime divisor from N. Its cofactor is larger than one. A minimal linear combination gives Bézout coefficients. These construct integer coordinates for the two label groups and two auxiliary odd moduli.
2. **Encoding.** Each vertex has a horizontal shift. Appending a face introduces a fresh factor r = 1 + cM, where M is the preceding modulus. Multiply all old shifts by r and add M precisely for vertices outside that face. Members of a face share a divisor. For a nonface, the shifts generate the horizontal direction modulo M. The induction in `encode` proves both assertions.
3. **Witnesses.** A shared divisor allows the two labels to be decoded in opposite orders on different residue classes. The supports force the full period. The same tiles project bijectively modulo N. Offsetting the integer lifts by vertex-dependent multiples of P separates even duplicate incidence patterns.
4. **Obstruction.** A shifted sum over a cyclic label orbit has one exceptional term. Summing the cover equations around the orbit gives a recurrence whose deviations from one alternate sign. An odd return forces zero deviation. Applying this argument to both factors shows that the projected mass has one occupied label and is invariant under each chosen shift. If coverage varies along a horizontal shift, the same label stays occupied at every vertical level. Generation and uniqueness then give vertical periodicity. Otherwise the horizontal direction is itself a period. Both alternatives contradict exact period P.

The complete argument uses Lean Init only. The Python examples in the parent research repository are independent checks and are never imported.

## Prior work and scope

The [initial proof note](https://github.com/Svyable/500/blob/ae14cab5dcf12189ee17387dab525757915501f0/novel/404-no-helly/Universal.md) presented this construction. The earlier [universality theorem](https://github.com/Svyable/500/pull/157) allowed the size to depend on the pattern. The [six-element obstruction](https://github.com/Svyable/500/pull/258) and [block transfer](https://github.com/Svyable/500/pull/264) concerned minimal incompatible families. Here the size is prescribed first and the incidence pattern is arbitrary.

A focused December 2026 search for simultaneous integer tilings, least periods of shared complements, Helly obstructions and universal compatibility did not locate an external statement with these quantifiers. [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849) study prime-power cardinalities. [Positive-definite weak tilings in cyclic groups](https://arxiv.org/abs/2612.15147) treats a different common-complement hypothesis. Neither comparison establishes priority. The result is a prescribed-period variant. No resolution of a broader tiling conjecture is claimed.

## Reproduction

Run `lean -DwarningAsError=true -o Solution.olean Solution.lean` and `LEAN_PATH=. leanchecker Solution` with the pinned toolchain. In the source project, `bash check.sh` also builds a temporary, statement-only Challenge and runs Comparator. The Challenge proof slot exists solely for comparison. No Solution proof imports the Challenge. The standalone export contains a conventional Challenge.lean for Palomar and the same Solution bytes.

Sven Hardy Benson directed this work. ChatGPT contributed the construction, argument, Lean implementation, tests and documentation. The work has not been independently refereed.
