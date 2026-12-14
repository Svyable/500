# Atlas 460 · Eleven points in a square

The unrestricted eleven-point optimum remains open here. The Lean result
is an attained lower bound and an exclusion of nearby competitors. Nothing
in this directory changes the status of the asymptotic problem.

## Theorems

Use the order below and divide the first column of each pair by 6 and
the second by 9. This is the [Goldberg configuration (1972)](https://math.tejstead.com/heilbronn/square/11/).
The [coordinate record](https://math.tejstead.com/heilbronn/square/11/points.txt)
uses rounded decimals. We use exact fractions throughout. See also
[Sudermann-Merx, arXiv:2603.11107v3](https://arxiv.org/abs/2603.11107v3).

```
(2,0) (4,0) (0,2) (6,2) (2,4) (4,4)
(0,6) (6,6) (3,7) (1,9) (5,9)
```

The namespace is `ProofAtlas500.Heilbronn`.

* [Goldberg.lean](Goldberg.lean) checks every unordered triple in the
  kernel. Exactly 28 of 165 attain the minimum of 4 in determinant units.
  The conversion factor to ordinary area is 1/108.
* [Rigidity.lean](Rigidity.lean) proves `unit_square_goldberg` for actual
  real-valued coordinates. Every triangle has area at least 1/27 and
  indices 0, 1, 2 attain it.
* `unit_square_rigidity` proves that if each labelled point moves by
  at most 1/120 horizontally and 1/90 vertically within the unit square,
  and all triangles still have area at least 1/27, every point stayed put.
  This includes the boundary of the box. There are no symmetry, orientation,
  fixed-edge or rationality assumptions. The same conclusion applies after
  relabelling or applying an isometry of the square to the whole problem.
* `strip_rigidity` only requires **one** of those two coordinate bounds.
  It requires each originally positive minimal determinant to remain at
  least 4, in the 6 by 9 normalization. The other coordinate can range
  across the entire rectangle. A better configuration in either strip
  must reverse at least one of these orientations.

## Quantitative stability and a larger exclusion region

Let u and v be the largest absolute horizontal and vertical errors from
the labelled Goldberg points in the unit square. The Lean theorem
`unit_square_cross` forces equality pointwise for any configuration with
minimum area at least 1/27 when

$u+v<2/27,\qquad u\le 1/120\quad\text{or}\quad v\le 1/90,$

where the sum condition is required in both cases. For example, the
closed rectangles of radii (1/120, 1/16) and (1/16, 1/90) both work.

The stronger `contact_stability` works in the 6 by 9 rectangle. Assume
all absolute determinants are at least 4 − δ for δ ≥ 0. For each of the
28 original contacts, enclose its three displacement vectors in an
axis-aligned box with arbitrary center and half-widths R, S. Require

* 18R + 12S + δ < 8, and
* R ≤ 1/20 or S ≤ 1/10.

The center, widths and choice of narrow direction may vary by contact.
Every point then moves by at most 60δ horizontally and 120δ vertically
in these coordinates. For an area shortfall ε in the unit square, take
δ = 108ε and divide the two displacement bounds by 6 and 9 respectively.
`cross_stability` specializes this result to a common centered box.

To control sign changes, replace the horizontal and vertical coordinates
in separate steps. Centering the unchanged projection gives determinant
losses of at most 18R and 12S. A sign reversal would cost at least 8 − δ.
For global displacement maxima r and s in the two directions, translation
invariance bounds the quadratic remainder on each contact by either
4Rs or 4rS. Thus E = δ + max(s/5, 2r/5) works simultaneously. The cone
bounds below give E ≤ δ + 24E/25, hence E ≤ 25δ.

This leaves competitors outside these neighborhoods unresolved. No new
global bound or priority claim is intended.

## Why the exclusion works

Write the offsets in the 6 by 9 rectangle as (xᵢ,yᵢ). Put
R = max |xᵢ| and S = max |yᵢ|. At a positive contact the new determinant
is 4 + L + Q. The linear term L is its differential and Q is the signed
determinant of the three offset vectors. The sum of the absolute cyclic
differences of three numbers in [−R,R] is at most 4R. Expanding Q along
the y coordinates therefore gives |Q| ≤ 4RS.

The key certificate is `cone`. Take the 28 inequalities L ≥ −E and the
eight inward wall inequalities. For each sign of each coordinate a
nonnegative rational combination proves R ≤ 12E/5 and S ≤ 24E/5.
The multipliers were found by linear programming. Lean verifies all 44
identities directly with `linear_combination`. The solver is unnecessary
for replay.

For the signed strip take E = 4RS. If R ≤ 1/20 then S ≤ (24/25)S.
If S ≤ 1/10 then R ≤ (24/25)R. Either forces both to vanish.
For the unsigned box put r = max(R,S/2). Each of the six terms in L
is bounded below by −9r or −12r, three of each. Hence a determinant
starting at 4 cannot reach −4 for r ≤ 1/20. With E = 8r² the certificate
now gives r ≤ (96/5)r², forcing r = 0.

## Lean replay

Run `bash check.sh` in this directory with elan on PATH. The toolchain
is Lean 4.36.0 and the Mathlib revision is pinned in [lakefile.toml](lakefile.toml).
The elementary enumeration uses no axioms. The script checks the real
theorems against the standard three-axiom report. The C++ search is
independent of these proofs.

## Wider computational exclusion

[The integer search](tubes.cpp) covers a union of **continuous** boxes.
For each of the 11 points independently, require some integers i in 0…12
and j in 0…18 with

```
|x − i/12| ≤ 1/120,    |y − j/18| ≤ 1/90.
```

No positions, symmetries or boundary contacts are prescribed. Among
placements meeting the threshold, the calculation leaves only the two
Goldberg boxes, related by (x,y) ↦ (x,1−y). The local theorem handles
each entire remaining box. This wider conclusion depends on the C++
enumeration. It has no Lean certificate for that enumeration.

1. Scale the square to [0,7680] × [0,11520]. Half-widths are 64 and 128,
   clipped at the boundary. The determinant threshold is 6553600. Two
   points in the same box give determinant at most
   128 × 11520 + 256 × 7680 with any third point, below threshold.
2. Enumerate all 11-subsets of the 247 centers in increasing order, pruning
   only when too few candidates remain or a triple cannot reach the target.
   For each triple the determinant is affine in each individual coordinate.
   Testing x endpoints and minimizing/maximizing the linear form in y gives
   the exact range. All three products together are bounded in absolute
   value by 3 × 7680 × 11520, within signed 32-bit range.
3. The bit masks track the centers compatible with every previously chosen
   pair. There are 90 surviving placements. Keep the two incumbent boxes
   for the Lean argument. Bisect the other 88 into closed subboxes,
   discarding a child only if some triple fails throughout it. Reaching the
   resolution or work limit counts as survival. All 88 are excluded in
   3446 refinement nodes. No symmetry pruning is used.

Replay with a C++17 compiler on a 64-bit host, from this directory.

```sh
c++ -std=c++17 -O3 -march=native tubes.cpp -o /tmp/heilbronn11
/tmp/heilbronn11
```

The two output rows use grid indices. The next row counts calls at
depths 0 through 10 and reports the leaf count before refinement.

```
(2,0) (10,0) (6,4) (0,6) (12,6) (4,10) (8,10) (0,14) (12,14) (4,18) (8,18)
(4,0) (8,0) (0,4) (12,4) (4,8) (8,8) (0,12) (12,12) (6,14) (2,18) (10,18)
1 237 28203 1632192 48512085 628446692 2965564740 3925043080 1152197585 55721069 316310 coarse=90
refinement nodes=3446 survivors=2
```

For the grid alone, compile with `-DRADIUS=0`. For a small regression
test using the 7 × 10 grid and unchanged physical radii, use `-DSCALE=1`.

**Remaining gap.** The intervals around consecutive grid lines do not
cover the unit square. To exclude an improvement globally one must still
handle configurations with at least one point outside this union, even
after relabelling and square isometries. The box count gives no density
or asymptotic result.
