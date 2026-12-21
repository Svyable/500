# Review candidate for Palomar

**Restricted U-polynomial collisions in subcubic trees**  
Sven Hardy Benson (Svyable) · Lean 4.19.0 · Apache-2.0

The primary claim is Φ(14) ≤ 511 < 766. The two trees have equal multiplicities for every ordinary component-size partition after deleting k edges, for each k from 0 through 14. They are unrootedly nonisomorphic. This contradicts the proposed minimum in [Conjecture 15 of Aliste-Prieto, de Mier and Zamora](https://arxiv.org/abs/2002.08186). It leaves the exact minimum and Stanley's unrestricted conjecture open. No priority claim is made.

## Targets

| Declaration | Meaning |
|---|---|
| `CutTwins.Release.fourteen` | `Counterexample 511 14`, the primary submission candidate |
| `CutTwins.Release.thirty` | `Counterexample 8191 30`, a second instance |
| `CutTwins.Graph.Painted.book_tower` | Order 8·4ⁿ−1 and equality at every k with k+2 ≤ 2ⁿ⁺¹ |

The two finite statements explicitly include connectedness, acyclicity by peeling, degree at most three and failure of unrooted isomorphism. The model uses a concrete tree type and edge masks. Review the dictionary in [ORDINARY.md](ORDINARY.md), especially the removal of palette multiplicities. [README.md](README.md) gives the determinant proof. The change from agreement below r to agreement below 2r+1 comes from cancellation at the central coefficient. [Control.lean](Control.lean) checks the first rooted boundary.

## Replay

Run `python3 release.py` from this directory with Python 3 and the pinned Lean on PATH. The script builds into an empty temporary directory, rejects warnings, audits the three declarations, runs the independent finite arithmetic checks and writes `Stanley511.zip`. Inside the extracted archive, run `sha256sum -c SHA256SUMS` and repeat the same build. The zip includes the license and source, with no cached objects. The original proof stack is [#297](https://github.com/Svyable/500/pull/297) and [#301 at bc6d59f](https://github.com/Svyable/500/tree/bc6d59f4962027a1f325532ae9838e138ae529b8/novel/stanley-cut-twins).

This package is for review. Publication Comparator, registry acceptance and any priority determination require separate evidence.
