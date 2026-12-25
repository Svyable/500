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
