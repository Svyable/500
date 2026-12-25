# Erdős 36: cut-realizability spine (new research front)

**Statement:** find the exact limit of M(N)/N, where M(N) minimizes
the greatest signed difference count across balanced partitions of
[1,2N]. The FC file 36.lean pins this definition, and the original
problem dates back to Erdős 1955.

## Priority before proof
- FC main retains the exact-value question as open. Open PRs 8432,
  9297 and 9467 concern existing bounds, not the exact value.
- White (2023), arXiv:2201.05704, and later methods use Fourier/convex
  constraints; Haugland's step-function upper formulation is classical.
- Tao's live optimization ledger, https://teorth.github.io/optimizationproblems/constants/1b.html,
  tracks stronger claims around 0.380700126785831 (lower) and
  0.380854836238248473341 (upper), as of Dec 24 2026. These are cited
  as reported claims, not independently verified here. No existing
  registered exact endpoint was found in the first duplicate scan.
- The cut inequality itself is classical. No priority claim for it.

## Middle-out attack
For five actual binary marks at locations i,i+s,...,i+4s, at most six
of ten pairs can cross the partition. Sum over every admissible i.
The resulting exact inequality retains all ten shifted windows.
When aligned on a cycle this reduces to
4 C(s)+3 C(2s)+2 C(3s)+C(4s) <= 6W.
On an interval, use the exact windowed version, NOT this cyclic formula.

Why this is a stronger relaxation: on the cyclic five-label space,
put d(i,j)=5/8 for i != j and d(i,i)=0. This obeys all triangle and
triangle-perimeter constraints. Its translation-invariant correlation
1-2d is the centred simplex Gram matrix, PSD by a sum of squares.
Yet the ten pair distances sum to 25/4 > 6, so it cannot be the
disagreement profile of any probability mixture of genuine cuts.
The gap appears before rounding or numerical error.

## Target
Compose with the actual signed integer overlaps (not circular
correlation), lift odd-window cut inequalities to boundary-aware
linear constraints, and insert them into the sharpest licensed dual
relaxation. A genuine improvement must beat the live lower record,
not merely the 2022 White bound. Sharp five-mark constraint and
fractional control are candidates pending dedicated Lean replay.
No claim of a new numerical bound or resolution yet.

## Deeper prior-art reconciliation and stronger next seam

Samar [Sam2026d] already used signed K5 cut hypermetrics (Nov 2026);
[Sam2026e] added K7/K9 and boundary RLT constraints. These are in Tao's
live ledger and predate this packet. The initial cut files are
therefore an adapter, not a new constraint claim against those donors.

We next lift to exact whole-word conservation, not separate pairwise
constraints. For length-r words sampled along step s, every function
g on the full word space satisfies the exact sliding-window identity
sum_{i<L}g(prefix_i) + sum_{j<s}g(word_{L+j})
= sum_{i<L}g(suffix_i) + sum_{j<s}g(word_j).
Choosing indicators gives all joint-marginal conservation rows; the
boundary term is pinned, not dropped. This is the word-flow relaxation
(de Bruijn graph viewpoint). Full distribution conservation is a
stronger condition than matching pair marginals.

Falsifier: sample the four words (a,b,a XOR b,NOT a), a,b uniform.
Both length-three marginals have uniform pair distributions for
every distinct pair of coordinates, but the prefix always has even
parity and the suffix always odd parity. They cannot agree as joint
distributions in a repeatable stationary local-word model. This
control is not a counterexample to the conjecture, nor evidence that
an optimum of the existing global SDP violates the stronger rows.
The next gate is to match the precise donor variables and test
strict improvement on the actual relaxation; no duplicate record.

## A stronger targeted separation: all integer hypermetrics are insufficient

The licensed Samar Lean donor (6cd3294, Apache-2.0) already proves
`hypermetric_odd_nonneg` for arbitrary integer coefficients, not merely
signed K5/K7/K9. Its actual SDP variable is `binZ`, and the soundness
adapter operates on signed pair matrices. The latest Fourier 9D
certificate 9ecfb98 is cite-only (no LICENSE at its pinned root;
not independently replayed). This is why a new signed K5 or K9 row
would duplicate existing machinery.

Our next attack uses the classical Grishukhin seven-point inequality,
see Deza–Laurent, Geometry of Cuts and Metrics (1997), §30.5. Validity
can be verified directly on the 128 cuts. The exact rational witness
has distance 2/3 on ten specified pairs, 1/3 on the remaining pairs.
Its Gram R=1-2d is positive definite (exact LDL), and it violates this
cut inequality by 1/3. Stronger than a finite guard sweep, every odd
integer weight b satisfies bᵀRb≥1: Z=3R is integer and has diagonal 3,
off-diagonal ±1. For odd sum b, bᵀZb≡3 (mod 4), and PSD implies
nonnegativity; hence bᵀZb≥3. This is a short parity-plus-PSD spine.
The independent search produced this witness and the exact checker
also verifies R≥I/16, 39,636 low-norm guards and the 128 genuine cuts.
The Lean candidate certifies the square decomposition and unbounded
odd-weight floor, with Grishukhin credited for the cut inequality.

This separates the donor's entire odd-hypermetric-plus-PSD *local*
constraint family from the cut-realizable cone, not necessarily the
donor's full global boundary/Fourier relaxation. The next step after
replay is to add this classical non-hypermetric cut to the actual
binZ-derived variables and seek improved exact dual certificates.
No new numerical lower bound or global exact endpoint claimed.
