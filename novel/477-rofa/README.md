# Every symmetric spider is 0-rotatable

**Theorem.** Let k,n ≥ 1. Join k paths of n edges at one common endpoint.
For any chosen vertex there is a bijection from vertices to 0,…,kn that
sends it to zero and induces a bijection from edges to 1,…,kn by absolute
differences.

[Statement.lean](Statement.lean) defines the graph and both bijections
using only Init. [Main.lean](Main.lean) proves `Rofa.zeroRotatable : Conjecture`.
There is no lower cutoff on n beyond positivity. The graph includes paths
(k = 1 or 2) and stars (n = 1).

## Scope and prior work

* [Rofa, pp. 3 and 14](https://arxiv.org/pdf/2312.16235) defines symmetric
  spiders by **equal** leg lengths and states this conjecture specifically.
  The abstract also mentions all spiders. Unequal legs, arbitrary rooted
  symmetric trees and the full ProofAtlas #477 graceful tree conjecture
  are outside the claim.
* Rofa treated lengths through three and [the length-four paper](https://arxiv.org/abs/2611.29448)
  treats the next case. [Our earlier length-five directory](../477-spider-five/)
  is superseded for this statement.
* **Prior proof credit goes to Alpar Garib** and the collaborators credited
  in [solved-conjectures](https://github.com/alpargarib/solved-conjectures/tree/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders).
  That repository reports Lean proofs for n ≥ 5 and invokes earlier papers
  below five. Its [written argument](https://github.com/alpargarib/solved-conjectures/blob/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders/PROOF.md)
  uses the same path and alternating-block construction up to indexing.
  This overlap was identified after the local theorem compiled. No priority
  claim is made. This directory imports no external proofs and checks all
  lengths together. The external build was not audited here.
* The path ingredients are classical. See Rosa's *Labeling snakes* (1977),
  [Panpa, Imnang and Wasuanankul](https://onlinelibrary.wiley.com/doi/10.1155/jama/5826777)
  and [Cattell](https://doi.org/10.1016/j.disc.2007.03.046).

## Proof

Choose the distinguished leg first and write d for the desired depth,
including d = 0 for the hub. Set C = ⌊n/2⌋ and N = kn.

**One special path.** Except at (n,d) = (4,2), take an alpha labeling
of the n-edge path with the desired vertex at an extreme. Orient it so
even depths are low. Leave [0,C] unchanged and increase the higher labels
by N−n. Each edge crosses this cut, so the weights become N−n+1,…,N.
The desired vertex now has label 0 or N. The common hub has label r ≤ C.

**Fill the interval.** Let t = k−1. Choose a graceful permutation g of
0,…,n−1 starting with r+n−C−1. On ordinary leg i, numbered from zero,
use at depth j+1 the label

    C + 1 + g(j) + n B(i,j)

where B is i for even j and t−1−i for odd j. For fixed j, B permutes
the blocks. Distinct j give distinct residues. Thus these labels fill
[C+1,C+tn] exactly once. The hub edges have weights (i+1)n.

**Why collisions cannot occur.** Each internal difference is a multiple
of n plus a nonzero signed step of g of magnitude below n. Hence it
misses every hub weight. Compare two internal edges, reversing one if
necessary to agree in sign. Both pairs of block indices sum to t−1.
Their signed block differences therefore differ by an even integer.
The two signed steps differ by strictly less than 2n, forcing that even
integer to vanish. Equality of absolute steps fixes the position in g.
A reversed match would equate a nonzero step to its negative. Thus the
orientation agrees and the block fixes the leg. See `align` and `blockFan`.

**The exceptional center.** At n = 4 and d = 2 a single path can read
1,4,0,2,3. For k ≥ 2 use hub 4 and rows (N−2,0,N,1) and (N−3,2,N−1,3).
They reserve the eight largest weights. Apply the same interval argument
with C = r = 4 to the remaining legs. Finally exchange the designated leg
with leg zero and complement all labels if necessary.

## Checking the path lemmas

Alpha.lean stores a low label directly and a high label as its distance
from the maximum. Consecutive sums then encode edge weights. The splice
lemma joins two such paths by checking one boundary sum. Positions.lean
uses reversed initial segments and strong induction to prescribe the
first value or the zero position. It also checks the two short residual
sequences in the kernel. Path.lean handles the missing central starting
value for ordinary graceful permutations by translating a smaller path.

Run `./check.sh` with elan. Lean 4.36.0 compiles all eight modules with
warnings fatal. The script replays each module with leanchecker, checks
the expanded theorem and axiom list, then requires two corrupted proofs
to fail. One removes block reflection and one repeats a vertex label.
