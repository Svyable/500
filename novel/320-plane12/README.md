# Atlas 320 · A ternary obstruction in order 12

[The five-flat search](FIVE.md) lowers the computational bound to four and gives two Lean certificates.

[The eight-flat counterexample](FIVE.md#why-testing-only-lines-in-flats-fails) proves in Lean that testing only lines contained in flats is insufficient.

See [nine-flat completion, the exact eight-flat example and the spread obstruction](SPREAD.md) for the earlier bound.

See also [the ten-subplane bound and equality reconstruction](SUBPLANES.md) and [the residual matrix calculation](RESIDUAL.md).

**Result.** An order-12 projective plane cannot contain a degree-three
maximal arc with the three-group incidence and colour traces specified by
`Arc.no_ternary_arc`. The class includes the entire explicit family below.
There is no assumption about automorphisms of the plane. Existence of an
unrestricted plane of order 12 and the prime-power conjecture remain open
in this work.

All theorem names below are in `ProofAtlas500.Plane12` in
[Ternary.lean](Ternary.lean). Run `bash check.sh` here with elan on PATH.
The script checks Lean 4.36.0 against pinned Mathlib, checks eight axiom
reports and separately replays [example.py](example.py).

## Which configurations are excluded?

A degree-three maximal arc has 27 marked points. Every secant meets the
arc in three points. Its traces form a Steiner triple system, meaning every
marked pair belongs to exactly one triple. Split the arc into three
nine-point groups, each carrying the twelve lines of the affine plane of
order three. Every other triple is transverse, with one point in each
group.

Colour the points in each group with 0, 1, 2, each used three times.
Take sums modulo three. Require every transverse triple to sum to zero.
The **direct incidence theorem** applies when each group has six lines
of one sum and three of each of the other two sums. The majority sum
can differ between groups. For this profile there is one parallel
direction consisting entirely of majority lines. Each other direction
has one line of each sum. Thus any two lines in the same minority
intersect on the arc, and each line of one minority meets two lines of
the other. These are precisely the intersection properties used by
`Arc.Layer`.

### An explicit family with 12⁹ labelled choices

In each group use row-major labels on the ordinary 3 by 3 affine plane.

```
0 0 1
0 1 1
2 2 2
```

Within each colour index the three points in row-major order by 0, 1, 2.
For each pair of colours (a,b), choose independently one Latin rule

```
z = r x + s y + t  (mod 3),    r,s in {1,2},    t in {0,1,2}.
```

Join point x of colour a in group A and point y of colour b in B to
point z of colour −a−b in C. Either input is recovered uniquely from
the other two points, since r and s are nonzero. This covers every
cross-group pair exactly once. There are 36 internal and 81 transverse
triples. Different rule tables give different labelled systems. No
count of isomorphism classes is asserted.

For the example's nine rules, exact enumeration finds 2,323 parallel
classes, and all 4,680 disjoint pairs of triples extend to at least one
such class. This makes the example a useful control against merely
checking whether each pair can be extended independently. The example
counts are computational. The exclusion uses no enumeration of parallel
classes.

## Direct proof from the arc

`Arc` retains just the secant incidence identities of a plane. The 130
outside points and 27 marked points are disjoint. Secants have length
13, three of those points marked. Every exterior–marked pair has one
join and distinct secants meet once. A hypothetical plane containing
the arc supplies these data by restricting its incidence matrix to the
117 secants. The other 40 lines are unused.

Each outside point selects a parallel class of triples. A secant is
selected ten times. Two secants with disjoint traces are selected
together once. Two that intersect on the arc never occur together.
`Arc.transfer` proves that summing the trace of any point
function over all selected secants just sums that function over the
arc. Use the three group indicators as the functions in `Layer.nine`,
with the same transverse indicator in all three layers. This gives
3t + number of transverse lines = 9 in each group. Thus all three have
the same internal count t, from zero through three.

The point colours supply the fourth function in `Arc.Ternary`. This
definition allows an arbitrary integer multiple of three on each line.
The six majority lines form Z, the lines of majority plus one form U,
and the lines of majority minus one form V. At each exterior point the
number of U lines minus the number of V lines, plus t times the sum of
the three majority colours, vanishes modulo three. `Arc.no_ternary_arc`
derives the contradiction from these marked-point conditions. Neither
a parallel-class cover nor its numerical moments are assumed in this
theorem.

## The counting certificates

The proofs also work for nonnegative rational weights on parallel
classes. Clear denominators to get nonnegative integer weights and
positive common scale m. Every disjoint pair has weight m. A given
triple is disjoint from 80 others and occurs with eight at a time, so
its total weight is 10m.

* **Aligned majority sums.** Let a, b, c be the Z counts in the three
  groups and p, n the total U and V counts. Each group contributes at
  most one U and one V. When the majority sums add to zero, p and n
  agree modulo three. The local inequality is
  a+b+c ≤ ab+ac+bc+pn. Its weighted left side is 180m. The Z pairs
  give 108m. Opposite minorities in different groups give 54m and
  those in the same group give at most 9m. Hence 180m ≤ 171m.
* **Shifted majority sums.** Reverse signs if necessary to make their
  sum one. Let a,b count the Z lines in the first two groups and z the
  V lines in the third. The local inequality
  3z(t−1)+2ab ≤ 2(a+b)(t−1)+(a+b)z gives 90m ≤ 84m. Here a line
  weighted by t contributes 12m, obtained by pairing with every
  internal line of a different group.

`no_regular_cover` combines the two inequalities. Both are independent
of any choice of transverse Latin square.

## Beyond the six-three-three case

`Palette.flat` is a second theorem at the level of projected weighted
incidences. Its six possible histograms are (12,0,0), the three rotations
of (6,3,3), (3,9,0) and (3,0,9). Only the first can occur in a cover.
Here is the argument for applying this projection to a tripled system.

1. `Nine.normalized` checks the histogram and minority directions after
   putting two points of colour zero at (0,0) and (0,1). This coordinate
   change is available by translating the first point to the origin and
   extending their difference to a basis. The Python census also checks
   all 1,680 balanced labellings without normalization.
2. Use the class weights as the measure. For each group take the three
   sets of lines of given colour sum and their complements. The charge
   is the sum of those residues in the class. At t=1 the sole selected
   line fixes the charge. In a middle profile rotate the three sets so
   that the majority becomes zero. This changes the charge by a constant
   times t modulo three. The parallel directions from step 1 give the
   minority bounds and partner condition required by `Palette.rotate`.
3. Fix a line of colour i in the first group. Pair it with the lines of
   colour j in the second and with all lines except colour −i−j in the
   third. At t=1 at most one such partner can occur. At t≥2 there are
   at most 2t ≤ 3t−2. Summing against the fixed line gives a capacity
   of 3·12−2·10 = 16 partners. Thus the second frequency exceeds the
   required third frequency by at most four.
4. `profile_cases` checks all 216 ordered profile triples in the kernel.
   The six permutations of that test leave either three flat profiles
   or three middle ones. The latter contradict `no_regular_cover`.

The abstract projection and the normalized table are checked in Lean.
The identification of an arbitrary affine tripling with these inputs
is the written argument above. The direct incidence theorem does not
depend on this broader identification.

**Written consequence.** If the transverse law is vector addition
x+y+z=0 over the two-dimensional vector space over F₃, apply the
projection to each coordinate. Every internal triple must then sum
to the zero vector, so it is a natural affine line. The 12 lines of
each group and the transverse triples together form AG(3,3), using
the group index as the third coordinate. Tomar's Theorem 5.3 excludes
an integral class cover for that last case. This last citation is
external to the Lean development. The flat case itself is not excluded
by the fractional argument.

## Context and scope

* [TheoremDB P2614](https://theoremdb.org/statements/projective-plane-order-12/)
  gives the 157-point existence question.
* [T. S. Tomar, Subplanes of order 3 and maximal arcs in projective planes
  of order 12](https://hexagonmath.org/pdf/2611.00389v1), Lemma 5.2,
  Theorem 5.3 and Conjecture 8.4, supplies the class-cover context.
* [X. Song, Residual Resolvability and Fractional Class Covers in Steiner
  Triple Systems of Order 27](https://aixiv.online/abs/2612.01755)
  studies fractional obstructions on individual systems.

The present argument supplies a family exclusion. It does not require
or prove that every order-12 plane contains any maximal arc, or that
every Steiner triple system on 27 points has this group structure.
