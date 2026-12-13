# Atlas 320 lane #5 · Residual 40 lines: fractional extension collapses

**Verdict: NOT SOLVED, order 12 not decided.** The fractional control
surviving the class-cover counting does **not** extend fractionally to
the residual lines: any exact residual incidence is automatically
integral (Lean-proved collapse below), and the uniform fractional
incidence fails the Gram identity by exactly `3/10`. The remaining
object is an integral decomposition, stated exactly; constructing or
excluding it for a specific Steiner triple system is the flip.

## Setup (written counting)

Hypothetical plane of order 12 (157 points, 157 lines of 13 points)
containing a degree-3 maximal arc `F`, `|F|=27`. Secants: 117 lines
meeting `F` in a triple (the STS(27) blocks), each with 10 exterior
points. Every line through an arc point is a secant (13 lines, 26 other
arc points, 2 per secant), so the remaining `157-117=40` lines meet
`F` in 0 points: the **residual lines**, 13 exterior points each.
Exterior points: 130, each on 9 secants (its resolution of `F` into 9
blocks) and therefore on exactly 4 residual lines. Incidences:
`40·13 = 130·4 = 520`.

Two exterior points are **joined** if their resolutions share a block
(their joining line is that secant; 81 joined neighbours each), else
their joining line is residual (48 nonjoined neighbours each).

## Exact equivalence (written)

A plane with maximal arc is equivalent to the following integral data:

1. an STS(27) on `F` (117 blocks);
2. 130 resolutions (parallel classes), each block in exactly 10, each
   pair of disjoint blocks in exactly 1 (the class cover);
3. a **residual decomposition**: 40 subsets of the 130 resolutions,
   each of size 13, each resolution in exactly 4, each pair of
   nonjoined resolutions in exactly 1 (joined pairs in 0).

Forward: restrict the plane. Backward: lines are 117 secants
(block + its 10 resolutions) and 40 residual lines. Point pairs:
arc–arc by the STS, arc–exterior by the resolution, exterior–exterior
by joined/residual dichotomy. Line pairs: secant–secant meet at an arc
point if blocks intersect, else at the unique common resolution;
residual–residual meet once by (3) plus `130·C(4,2)=780=C(40,2)`;
secant–residual meet at most once (two common resolutions would share
the secant's block, i.e. be joined, contradicting (3)) and exactly
once on average (`10·4=40` incidences over 40 residual lines), hence
exactly once. So (1)+(2)+(3) reconstructs the plane. In particular the
class cover (2) alone — the object the ternary obstruction in
`Ternary.lean` attacks — is exactly half the data; (3) is the other
half, and it is not implied by counting.

## Fractional test

Residual incidence matrix `N` (130×40). Integrally,
`NᵀN = 12I + J₄₀` (diagonal 13, off-diagonal 1: two residual lines meet
once), trace 520, and `NNᵀ = 4I + A` where `A` is the nonjoined graph:
spectrum forced to `48¹, 8³⁹, (-4)⁹⁰` (nonzero eigenvalues of `NNᵀ`
equal those of `NᵀN`: 52 and 12). So the joined graph on 130 exterior
points would be strongly regular with those parameters — a necessary
condition on the resolution system (2) alone, checkable before (3).

**Collapse (Lean, `Residual.lean`):** if `N` has entries in `[0,1]`,
row sums 4, and total squared mass 520 (the Gram trace), then every
entry is 0 or 1. Proof: `Σ(x−x²)=520−520=0` with each term
`x(1−x) ≥ 0`. Hence there is no genuinely fractional residual
extension: fractional class-cover weights cannot be completed to a
fractional plane; the extension step is integral or nothing. The
uniform control `N ≡ 1/10` has correct row/column sums but Gram
off-diagonal `13/10 ≠ 1` (excess `3/10`, Lean + checker). Likewise on
the ternary example STS (`example.py`): 2,323 parallel classes,
disjoint-pair multiplicity ranges 4..37, so uniform class weights of
total 130 give pair coverage `130·mult/2323 ≠ 1` everywhere — the
uniform fractional control does not even survive the class cover
there (consistent with `Arc.no_ternary_arc`).

Labels: equivalence and spectrum **written**; collapse and counts
**Lean** (exit 0, `-DwarningAsError`, axioms ⊆ standard three, zero
sorry); multiplicity range **computational** exact checker
(`check_residual.py`, `python3 -O`, falsifier/boundary controls).
Run `bash check.sh`. No Palomar/upstream/external action.

## Residual / exact flip

Does not decide order 12, and does not exclude any STS beyond the
ternary family already excluded. Flip, in leverage order:

1. For a candidate STS(27) with a class cover (2) — first find one;
   the flat-profile case surviving `Palette.flat` is the candidate
   pool — test the forced spectrum `48¹,8³⁹,(-4)⁹⁰` of the nonjoined
   graph. Failure excludes that resolution system without touching (3).
2. Exact-cover/SAT search for (3) given (2): 40 13-subsets, each
   resolution degree 4, nonjoined pairs covered once. Success
   reconstructs a plane with maximal arc (then check the full plane
   axioms from the equivalence); exhaustive failure excludes that STS.
3. Prove (2)⇒(3) impossible in general (e.g. via the spectrum plus
   Krein-type conditions on the joined graph), which would exclude
   maximal arcs of degree 3 in order 12 outright — still not the
   plane itself, which need not contain such an arc.
