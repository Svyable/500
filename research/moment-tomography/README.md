# First ambiguity for binary row-and-column moments

This standalone mathematical formalization gives an exact finite boundary for
consecutive integer coordinates and binary grids. All three measured moments
are the ordinary unnormalized moments of orders 0, 1 and 2; no cyclic wrap,
non-binary entries, noisy measurements, or higher-order theorem is claimed.

## Source and scope

The one-dimensional switching pair {0,4,5} versus {1,2,6} is classical; see
Viviana Ghiglione, *Switching Components in Discrete Tomography: Characterization,
Constructions, and Number-Theoretical Aspects* (TUM dissertation, 2019),
chapter 4 §§4.1, 4.6.1,
[primary source](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=144).
T.J. Barton, [Hexagon 2612.08872v1](https://hexagonmath.org/2612.08872v1), reports
an everywhere-complementary eight-by-eight pair. The formal donor is
[ProjectDXAI/math MarginTomography.lean](https://github.com/ProjectDXAI/math/blob/78096ef/lean_bundle/coalescence_tomography/MarginTomography.lean)
at pin 78096ef (MIT code/proof license, T.J. Barton and DX Research Group;
[license](https://github.com/ProjectDXAI/math/blob/78096ef/LICENSE)).
The donor checks the complementary pair, not the classification below.
No donor proof code copied. No historical novelty claim.

## Exact endpoints

* On side seven, all ternary vectors with the three vanishing moments are
  zero or the two signs of a=(1,-1,-1,0,1,1,-1). The finite proof branches
  only over the last four coordinates and uses the three moment equations.
* Zero-padding gives uniqueness on every shorter side. Consequently any
  binary rectangle with either side shorter than seven is identifiable.
* On the 7×7 square every binary report collision has signed difference
  0 or ±aaᵀ. The positive/negative parts give distinct binary witnesses.
* The universal extra fixed-cell test is necessary and sufficient: exactly
  those cells outside the middle row and column separate every collision.
* For nonempty squares, an everywhere-complementary collision cannot occur
  before side eight, and the eight-by-eight complementary witness attains it.
  The seven-grid pair is not everywhere complementary.

The proofs use exact integer arithmetic. The ternary classification is
independent of any external numerical search. The first module leaves
the all-background fibre census and larger-grid structure open.

## The first advantage for adaptive readings

For a binary 9×9 image the instrument gives the exact sums of the bits
weighted by 1, i and i² on **every row and every column**, with i starting
at zero. How many additional cell readings always recover the image?
The readings are noiseless. Both strategies know the entire moment report
before choosing any cells.

Nine is the first square size where adaptivity helps. Below seven the
moments alone determine the image. At seven and eight, ambiguities exist
and the fixed cell (1,1) resolves every one of them. The proof at eight
pads a line with one trailing zero and reuses the nine-position check.
See [smaller_square_probes](NineProbes.lean). The table gives the sharp
bounds for side nine.

| Quantity | Sharp value | Lean declarations in `MomentTomography` |
| --- | ---: | --- |
| Largest number of images with one report | 6 | [fibre_bound9](NineBound.lean), [sample9_injective and sample9_reports](NineWitness.lean) |
| Fixed cell readings, worst case | 4 | [four_fixed](NineProbes.lean), [three_fixed_fail](NineWitness.lean) |
| Adaptive cell readings, worst case | 3 | [adaptive_three, two_adaptive_fail and probe_gap9](NineAdaptive.lean) |

**Why four suffice.** The difference of two candidate lines has entries
in {−1, 0, 1}. The three moment equations determine its first three entries
from the last six. Checking the 729 tails proves that any two positions
among 0, 2, 3 determine a line. Reading the four intersections of rows
0, 2 with columns 0, 2 now determines the two rows and then every column.

**Why three suffice adaptively.** A second consequence of the tail check
is that the sum of bits at 0 and 2 varies by at most one. Thus a column
of the four-cell panel cannot take both 00 and 11. At most one top pair
can leave both bottom cells free. Test for that pair first, or any
attained pair if the special one is absent. A single top-row reading
isolates it. For 00 or 11 use position 3. For a mixed pair one of
positions 0 and 2 works. On a hit, read both bottom cells. On a miss,
one more top reading fixes the pair, and at most one bottom reading
remains. This is an existence theorem for decision trees, with no running
time guarantee for constructing the tree from the reports.

**Why six is the maximum.** Each of the four panel margins varies by
at most one. Adding the two signed columns gives another ternary vector
with all three moments zero, so the total also varies by at most one.
The kernel checks all 64 choices of these five intervals. At most six
of the 16 panels survive.

**Why the bounds are attained.** Give positions 1, 4, 7 negative signs
and the others positive signs. The groups {0,1,5}, {2,4,6}, {3,7,8}
each have signed moments (1,4,24). For each of the six permutations
put a one where the row group maps to the column group, then flip the
bit when the two signs differ. All six grids have identical reports.
Two adaptive readings have only four possible transcripts. For three
fixed readings, undo the known flips. Each probe now gives two ones
among the six images. Six different three-bit words require at least
seven ones altogether. The formal check reduces all choices, including
repetitions, to the nine entries of a permutation matrix.

The proofs reuse `SameReports`, `sameReports_iff` and the binary
difference lemmas above. This is a finite result for side nine.
No mathematical priority claim is made. AI-assisted formalization
for Svyable's Proof Atlas. The [kernel workflow](../../.github/workflows/moment-tomography.yml)
builds the modules in dependency order, checks named axiom reports
and replays the proof terms with Lean's standalone checker.
