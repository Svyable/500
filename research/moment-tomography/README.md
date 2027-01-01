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

## Where the saving disappears

Let A and F be the worst-case number of additional cells needed by
adaptive and fixed protocols. A fixed list can depend on the report.
Repeated cells count toward the budget. The following bounds hold for
all attainable reports, with matching hard reports for the exact rows.

| Dimensions | A | F | Proof |
| --- | ---: | ---: | --- |
| Each side 9 or 10 | 3 | 4 | [adaptive_budget_iff and fixed_budget_iff](ProbeThreshold.lean) |
| 11×11 | 4 | 4 | [adaptive_eleven_iff and fixed_budget_iff](ProbeThreshold.lean) |
| 12×12 | 5–9 | 6–9 | [six_fixed_necessary](TwelveGap.lean), [four_adaptive_fail_ge_twelve](ElevenWitness.lean) and [fixed_large_rectangle](ProbeThreshold.lean) |

The fixed optimum is also four on 9×11, 10×11 and their transposes.
For every square of side at least nine, **four probes suffice if and
only if the side is at most eleven** under either protocol.

* At ten, the first two positive-degree moments determine the bit sum
  at positions 1, 4 and 7 modulo three. The possible triples within
  each class admit a single-bit test for any designated pair. After
  two marked bits are known, the entire line follows by checking 243
  ternary tails. [TenAdaptive](TenAdaptive.lean) uses the same
  [decision-tree lemma](NineAdaptive.lean) as at nine. [Zero extension](ProbePadding.lean)
  carries the six-image obstruction up to all larger rectangles.
* Through eleven, the four intersections of rows 3, 4 and columns 3, 4
  determine the grid by [two passes of line recovery](ElevenPanel.lean).
  At eleven, a report shared by ten images forces four binary readings.
* For each axis take a base word and several alternatives with its
  moments. Form a background by XOR of the two base words. For each
  pair of alternatives, flip the product of the two disagreement sets.
  [switchGrid_capacity](ElevenWitness.lean) proves that all these images
  and the background are distinct and have identical reports.

| Minimum of the two sides, at least | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Certified images in one report | 10 | 17 | 37 | 101 | 197 | 442 |
| Necessary probes, even adaptively | 4 | 5 | 6 | 7 | 8 | 9 |

## Large images

For 2^k ≤ n < 2^(k+1), the following finite inequalities give the
order of the saving for either strategy on the n×n square.

    2kn − k² ≤ n² − F ≤ n² − A ≤ 12(k+1)n

[dyadic_rectangle](DyadicProbes.lean) skips positions 1, 2, 4, …, 2^(k−1)
on both axes. On a line, parity of the remaining first moment recovers
the lowest missing bit. Divide by two and repeat. The fixed Cartesian
panel therefore costs (n−k)² probes. The [counting bound](ProbeCapacity.lean)
charges for every possible moment report and every leaf of its own
depth-d tree. Their product must cover all 2^(n²) images.

Thus both savings grow as Θ(n log n). The constants, the gap between
the two protocols at larger scales and the exact budgets from side
twelve onward remain open here. The finite result is
[square_probe_bounds](DyadicProbes.lean). No asymptotic library is required.

## One entire report at side twelve

For the ordinary checkerboard (zero at the origin), the precise costs
are **five adaptive probes and six fixed probes**. This result concerns
one complete moment report. It also gives a worst-case lower bound for
every rectangle whose sides are both at least twelve.

1. The alternating word with ones at the even positions has moments
   (6, 30, 220). [classify_base12](TwelveLine.lean) checks that just
   five binary words have these moments. Use 1365 as the background
   word, with the least significant bit at position zero.
2. XOR any compatible grid with the checkerboard. Every row and column
   is now zero or one of four disagreement words. None of the four
   supports contains another. Two different nonzero rows would force
   two strictly nested nonempty columns, by a finite test on the four
   supports. Consequently every nonzero grid of disagreements is a
   single rectangular product. [full_report12](TwelveFibre.lean) and
   [report12_cardinality](TwelveFibre.lean) identify the entire fibre
   with the background and 16 switches.
3. Four binary readings have at most 16 transcripts. The [explicit
   decision tree](TwelvePlan.lean) starts at (4,4), then reads (2,3)
   on zero or (0,0) on one. The same file certifies the six fixed
   cells (0,0), (0,4), (4,6), (6,11), (10,2), (11,8).
4. For any five proposed cells, record where each alternative disagrees
   with the base along each axis as a five-bit mask. Switch transcripts
   after subtracting the known background are the 16 pairwise ANDs.
   They would have to be distinct and nonzero. Every axis mask must
   have at least three set bits to allow four nonzero intersections.
   [five_intersections_fail](TwelveLower.lean) uses coverage constraints
   to reduce one axis to 615 cases. A checked permutation certificate
   reduces these to nine representatives, each incompatible with any
   second axis. Both reductions are checked by kernel computation.

[probe_gap12 and six_fixed_necessary](TwelveGap.lean) combine the results.
The upper bounds for this report need not hold for arbitrary reports.
