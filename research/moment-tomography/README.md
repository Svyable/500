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

The proofs use exact integer arithmetic; the ternary classification is
independent of any external numerical search. The all-background fiber census
and larger-grid structure are not claimed here.
