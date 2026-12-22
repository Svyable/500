# Restricted U-polynomial collisions in subcubic trees

Sven Hardy Benson (Svyable) · Lean 4.19.0 · Apache-2.0

For every integer $m\ge1$ there are nonisomorphic subcubic trees of a common order $v\le4(m+1)^2+1$ with identical ordinary uncoloured component-size partition counts at each cut count from zero through $m$. For every $m\ge13$ the **same pair** can be chosen with $v<P(m)$, refuting the proposed minimum in [Aliste-Prieto, de Mier and Zamora, Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11) throughout this range.

The prediction for $m\ge2$ is $P(m)=6\cdot2^{m/2}-2$ at even budgets and $P(m)=9\cdot2^{\lfloor m/2\rfloor}-2$ at odd budgets. The latter is the paper's $18\cdot2^{\lfloor m/2\rfloor-1}-2$.

## Review targets

All names below are in `CutTwins.Release` in [Release.lean](Release.lean).

| Theorem | What to check |
|---|---|
| `all_ge_thirteen` | Lead target. Both inequalities on one ordinary pair for every m ≥ 13 |
| `interpolated` | Uniform order at most 4(m+1)²+1 for every m ≥ 1 |
| `fifteen`, `sixteen` | 1,025 against 1,150 and 1,031 against 1,534 |
| `eighteen` | 1,055 vertices through 18 cuts |
| `factor_gap_three` | For every r ≥ 0 and m ≥ 19+3r the order satisfies 2ʳv < P(m) |
| `quadratic` | For each natural m, an ordinary pair of order below 8(m+1)² |
| `eventual` | For each m ≥ 17, a pair meeting the quadratic bound and beating P(m) |
| `factor_gap` | For every r ≥ 0 and m ≥ 18+4r, the same pair satisfies 2ʳv < P(m) |
| `thirteen`, `fourteen` | 511 vertices against 574 and 766 |
| `seventeen`, `thirty_small` | 2,047 vertices against 2,302 and 196,606 |
| `sixtyTwo` | 8,191 vertices against 12,884,901,886 |
| `thirty` | Original 8,191-vertex witness at 30, retained for compatibility |

## How the interpolation works

Write V for order plus one and R for the first cut count without guaranteed equality. The determinant construction takes (V,R) to (4V,2R+1). The second operation replaces A,B by [A,[L,B]] and [B,[L,A]], where L is a leaf. It takes (V,R) to (2V+2,R+1). At degree R the only unequal terms in a fork convolution come from its endpoints. A cut of the child edge uses the already equal degree R−1. Thus moving the first difference past the inner fork multiplies it by the same two constant factors in either placement. The two contributions cancel. The unequal child sizes force any isomorphism to match A to B. See `swapNear` and `exchange`.

Put N=m+1. At a power N=2^(j+1) exchange the jth original pair. This gives V=4N²+2 and R=N. At N=3 use V=32, R=3. Else recurse at floor(N/2) then apply the determinant. An even N which is not a power inherits V≤4N². For odd N the slack absorbs even the extra eight from doubling a power case. In both cases R≥N. At m=13,14 use the original 511 pair. At 15,16 the new bound suffices, and every two further cuts double the prediction plus two.

## Referee checks and literature boundary

* For a tree, k edge deletions give k+1 components. The paper keeps degrees through m+1. Our count includes the empty cut. `UnrootedIso` imposes only adjacency and bijectivity. Root preservation follows from the unique degree-two vertex.
* Masks occur once by `mem_ordinaryMasks` and `ordinaryMasks_nodup`. The count uses list permutation, preserving repeated parts. `partitionCoeff_of_score` takes a mask from either side to cancel a common positive fibre. If neither side has a mask both coefficients vanish.
* The [2017 PTE construction](https://doi.org/10.1016/j.disc.2016.09.019) already gives arbitrary-budget collisions. The [2021 rooted construction](https://doi.org/10.1016/j.disc.2020.112255) already uses recursive branch exchanges and supplies the precise comparison. The [2024 invariant paper](https://arxiv.org/abs/2402.10333) studies information recovered from the full invariant. A literature and web search for restricted U, smallest collisions and chromatic symmetric truncations did not locate the same quadratic bound. This is a limited search, with no priority claim.
* [Separate work in #307](https://github.com/Svyable/500/pull/307) reports smaller written examples by another construction. This archive makes no minimality claim. It proves neither equality of full chromatic symmetric functions nor a lower bound on the growth of Φ.
* The formal statement is expressed directly in the project's finite tree and cut model. Its interpretation as restricted U uses the tree expansion above. The finite modular checks in audit.py also find a mismatch at the first excluded degree for each tested exchange. Only the guaranteed agreement is part of the Lean headline.

## Model and independent replay

`WitnessBelow` requires equal order, connectivity, acyclicity by peeling, degree at most three, unrooted nonisomorphism and agreement for every partition at every allowed cut count. Review [ORDINARY.md](ORDINARY.md) for the graph dictionary and removal of palette multiplicities. [README.md](README.md) gives the determinant proof. The underlying stack is [#297](https://github.com/Svyable/500/pull/297) and [#301](https://github.com/Svyable/500/pull/301).

Run `python3 release.py` here with Python 3 and the pinned Lean on PATH. The script builds in an empty directory, rejects warnings, audits the sixteen named targets including the tower, runs independent controls and writes `Stanley511.zip`. In the extracted directory run `sha256sum -c SHA256SUMS` and repeat the same build. The archive contains source and license with no cached objects. The finite controls exercise both parities through 4,096. The universal claims rely on Lean.

This is a review candidate. Publication Comparator, registration and external acceptance require separate evidence.
