# Atlas 460 · Eleven points in a square

## Seven parallel strips

Choose any real slope parameter α, translation β and horizontal spacing
$0\le d\le 1/6$. A point $(x,y)$ in the closed unit square is admissible if

$$
|x-(\beta+\alpha y+c d)|\le\varepsilon
\quad\text{for some }c\in\{0,1,2,3,4,5,6\}.
$$

For $0\le\varepsilon\le1/64800$, [Seven.lean](Seven.lean) proves the following.

* `seven_strips_upper` gives an ordinary triangle of area at most $1/27$
  in every admissible eleven-point placement.
* `seven_strips` classifies equality. Up to relabelling and possibly
  replacing $y$ by $1-y$, every placement reaching the threshold is
  exactly the Goldberg configuration below. Heights, column occupancies,
  orientations and boundary contacts are free.
* `spacing_iff` gives a sharp threshold. For fixed ε and d, there exist
  α, β and an admissible placement reaching $1/27$ **if and only if**
  $6d\ge1-2\varepsilon$. The left and right walls contain points at
  equal height, so the shear cancels in the necessary inequality.
  For sufficiency use α = 0 and β = $(1-6d)/2$.

### Proof and reproduction

Sort by column and then by height. Replace the horizontal coordinates
by column numbers and multiply heights by 90000. Translation and shear
drop out of each determinant. Each horizontal error multiplies a height
difference of magnitude at most one in unit coordinates. Hence the new
absolute determinants are at least
$540000(2/27-3/64800)=39975$, since $6d\le1$.

Three points in one column are impossible. This leaves 77 occupancy
profiles. [Rules.lean](Rules.lean) derives the two possible determinant
signs as positive linear inequalities on heights and reflected heights.
An upper bound on two terms gives a lower bound on the third. Each
rounding step goes outwards and is checked by an integer inequality.
For a double column the gap rule uses a third point in an occupied
column at its actual distance.

[certificates.js](certificates.js) emits ordinary Lean proofs of all
profiles and a proof of coverage. Only 2121212 survives, with heights
within $1/90$ of one of the two indicated placements. For $6d\ge 1599/1600$, opposite
wall points interlace in height, forcing $|\alpha|\le1/375$ and bringing
the actual horizontal coordinates within $1/120$ of the corresponding
grid positions. The local rigidity result then applies. To remove that extra spacing assumption,
apply this first case to the configuration snapped to $x=c/6$ with all
heights unchanged. Some snapped determinant is at most 40000 in the
scaled units. The corresponding original triangle forces
$39975\le6d\cdot40000$, exactly the required coarse spacing bound. The proof
uses no trust in the generator or in the C++ calculation below.

Run `bash check.sh` with Node.js and elan. The script generates
`Profiles.lean`, compiles the proofs, inspects the axiom reports and
runs Lean's kernel replay. The generated file is disposable.

### Scope and related work

This resolves a restricted extremal problem. An arbitrary eleven-point
placement need not admit these strips. [Correia's separate computer-assisted
claim](https://doi.org/10.5281/zenodo.24895662) concerns the unrestricted
upper bound. We use none of its code or claims. We make no priority claim
and give no conclusion about the general asymptotic problem.

## Goldberg configuration and local rigidity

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

Run `bash check.sh` in this directory with Node.js and elan on PATH. The toolchain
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
