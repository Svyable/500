# Five hidden graphs on eight roles

For unweighted one-sided online bipartite matching with a uniformly
random arrival order, the worst-case competitive ratio of every randomized
policy is at most

    39,929,274,737,248 / 49,122,223,718,400
    = 1,247,789,835,539 / 1,535,069,491,200
    = 0.8128556021027903… < 0.812856.

This is a computer-assisted upper bound. The exact competitive ratio remains
open. The statement for online policies uses the mathematical reduction
below. Lean treats the resulting finite observation game. The generator
and the correspondence between that game and the graphs are outside the
kernel. See the Palomar staging notes before citing the formal result.

## Construction

Name offline roles a through h in order from the least significant bit.
Use online neighborhoods a, ab, ac, bd, X, Y, abcdefg, abcdefgh. Choose
the pair with integer weights as follows.

| X | Y | masks | weight |
|---|---|---|---:|
| bce | adf | 22,41 | 1569 |
| abe | cdf | 19,44 | 1280 |
| ace | bdf | 21,42 | 640 |
| abe | ef | 19,48 | 144 |
| abe | cf | 19,36 | 144 |

The weights sum to 3777. Every graph has the diagonal perfect matching.
Relabel offline roles by a uniform permutation independent of graph and
order. For models revealing arrival names, independently permute these
too. The visible stream of names is then independent of the entire
neighborhood stream. Fix it and all private coins before the argument.
The deterministic policy may know the prior and remember the entire past.

## Why the calculation works

A world consists of one weighted graph copy, one offline permutation and
one arrival permutation. Each of the 6,140,277,964,800 worlds has equal
mass. Fix a particular ordered prefix of observations, with underlying
set S. Every graph has distinct rows. Consequently each labeled graph
containing S realizes that prefix in exactly (8−|S|)! orders. The order
of past observations therefore has no effect on the conditional future
law. Conditioning on the actions of a fixed deterministic policy at that
prefix does not remove any worlds.

Let M(S) count compatible worlds for that specific prefix. Write V(S,U)
for the largest sum of future rewards over those worlds given used labels U.
At depth eight this is zero. Otherwise for each possible new neighborhood
x let T be S with x added. Add over x the larger of

* V(T,U) for skipping, and
* M(T) + V(T,U ∪ {b}) for each b in x outside U.

The common action is chosen after observing x and before the suffix.
These disjoint parts exhaust all worlds. Backward induction gives both
an upper bound on every policy, even with memory, and an attaining policy
for this prior. Identifying equal continuation values does not impose a
common action on distinct prefixes.

## Two exact computations

The JavaScript compiler classifies each graph subset by its incidence
matrix up to row and column permutations. It orders rows by size, tries
every order within ties, sorts columns lexicographically and minimizes
the resulting string. For each minimizing row order, the number of ways
to match columns is the product of factorials of equal-column runs.
The sum of those products counts all bijections to a fixed representative.
Distinct rows ensure that a column bijection determines the row order.
Each subset thus contributes weight times that count times the suffix
factorial to M. The compiler considers every possible next mask of a
permitted size, transports U by the minimizing column map and checks
the partition sum at every nonterminal state. All integer sums fit
within the exact range of JavaScript numbers. Its 37,189 reachable nodes
encode every skip, every legal match and the multiplicity of every
observation. Identical expressions share storage.

The C replay independently retains ordered arrivals, sorting only columns
by observed incidence history. For any fixed prefix, the hidden used
positions inside each class of indistinguishable labels are uniformly
distributed over subsets of the given size. Averaging the continuation
array within each class after maximizing over the revealed move performs
exactly this conditional expectation. The factor 8! is included at leaves.
The code checks divisibility at every average. At most 5 times the sum
of 8!/j! for j from 0 to 8 trie nodes are needed, below 550000. Even a sum
of 256 full score bounds fits signed 64 bits.

## From a distribution to fixed graphs

Integrate the deterministic inequality over independent private coins
and any independent arrival names. The finite average over fixed labeled
graphs is bounded by the displayed ratio, so some fixed graph has at
most that expected ratio over order and coins. This quantifier is per
algorithm. To handle additive constants, take k independent copies and
reveal their component labels. Fix the uniform interleaving of component
slots and the complete inputs of the other components, together with the
coins. Simulating those slots induces a valid local policy without future
local information. Sum the k expectations and average over fixed graphs.
The optimum is 8k and the maximum degree on both sides is at most eight.

## Replay

Run `bash replay.sh` in this directory with Lean 4.19.0, Node 20 or later,
Python 3 and a C compiler. The generated Table.lean contains a shared
game term. The custom elaborator builds proof terms from the four
constructors in Core.lean. It cannot bypass the kernel's checks of their
arithmetic indices. The game semantics allow distinct choices across
copies. Solution.lean records exactness, attainment, the strict comparison
and the bound for finite integer-weighted mixtures.

## Search and priority audit

The earlier seven-row construction is in the parent directory. A search
over sparse rows with dense final rows found the first graph above alone
at 0.8137441852826. A 5:4 mixture of the first two reached 0.812970814441.
Coordinate searches with more support gave the five weights above.
No assertion of optimal weights or smallest instance is intended. In
448 tested nine-role extensions the best search estimate was 0.81702097.

* [Chierichetti, Giacchini, Panconesi and Vattani](https://arxiv.org/abs/2504.14251)
  gave the 0.82062… impossibility bound.
* [Dütting, Feldman and Molina](https://arxiv.org/abs/2610.19866) separate
  known and unknown laws. A policy knowing a Poisson law faces a different
  input model.
* [Davis project, 14 December 2026](https://itsdavis.com/solved-conjectures/results/random-order-online-matching/)
  records 0.8169 for the same basic model with additional extensions.
  We make no claim for advice or high girth.

Targeted searches on 20 December 2026 found no equally strong numerical
upper bound in the same model. This does not establish priority. Refer
to the problem by title because ProofAtlas importance ranks vary.
