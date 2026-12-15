# The finite Erdős–Kleitman value e(13,4)

**Result (computer-assisted):** the largest family of subsets of a 13-element
ground set with no four **distinct**, pairwise disjoint members has size
**7936**, and every extremizer is the displayed family up to relabeling.
The upper bound and equality case are a written reduction plus an independently
replayable exact integer certificate. The lower witness and the abstract
certificate-soundness theorem are checked in Lean. The full numerical upper
bound is **not** currently a Lean declaration. No priority claim.

## 1. Lower bound

Give vertices 0 and 1 weight two and the others weight one. Take all subsets
of weight at least four. Four disjoint members would have total weight at
least sixteen, but the ground set has weight fifteen. The family includes
all 7814 sets of size at least four, all
`binom(13,3) - binom(11,3) = 121` triples meeting the two heavy vertices,
and the one pair of heavy vertices. Hence its size is 7936.
`Lower.lean` checks both the matching claim and the exact cardinality.

## 2. Upper-bound reduction

Let F have no four distinct pairwise disjoint members and suppose it has at
least 7937 members, i.e. at most 255 omissions.

**Empty set.** If ∅ is present, a uniformly random partition of [13] into
blocks of sizes 4, 4, and 5 must have an omitted block. Let (m_j) count
omitted j-sets. By expectation,
1 ≤ 2m₄/715 + m₅/1287 ≤ 2(m₄+m₅)/715.
Therefore m₄+m₅ ≥ 358, already too many omissions.

**Extremal normalization.** Among maximum-size families with no four
disjoint members, choose one minimizing the sum of all element indices over
all members. It cannot contain ∅ by the preceding argument. It is upward
closed: adjoining all supersets of its nonempty members cannot create a
matching, as each of four disjoint supersets would supply a distinct,
nonempty member inside it.

For indices i<j, the ordinary ij-shift replaces a member A by
(A-j+i) exactly when (jin A), (i
otin A), and the replacement is
not already a member. The shift is size-preserving and maintains
matching-freeness. Indeed any new matching contains at most one new set
(A-j+i), because each new set contains i. If none of its other three
sets contains j, revert to A. If another member B contains j, the
presence of B after shifting implies that (B-j+i) was already in the
old family. Replace the new set by A and B by (B-j+i); these four old
sets are still distinct and disjoint. A nontrivial shift strictly decreases
the total index sum. Our extremizer is therefore fixed by every shift.

**Propagation.** If A is omitted, then every subset of A is omitted.
Also any rightward shift of an omitted set is omitted, by contraposition
of the preceding fixed-point property. Thus if A has ordered coordinates
(a_1< … <a_s), then an ordered set (b_1< … <b_t) is forced
omitted whenever (t ≤ s) and (aᵢ ≤ bᵢ) for (1le ile t):
take the first t coordinates of A and shift them to the target from
largest to smallest. Shifting in that order avoids collisions. Denote
this safe deduction by `force_out(A)`.

## 3. Exact certificate

Represent each subset by a 13-bit integer, and the set of known omissions
by a bitset with 8192 bits. Start with the empty subset omitted. Each row
of `certificate.tsv` names a partition of the entire ground set into
four nonempty blocks. These four blocks are distinct because they are
disjoint and nonempty. At least one block must be omitted. The checker
covers all four possibilities, unioning the corresponding forced
exclusion set into the same evolving omission state. A child closes only
when its state contains at least 256 different omissions; every other
child requires the next preorder node. The checker rejects short or
trailing certificates, malformed partitions, and vacuous partition
queries already met by the current omissions. Induction on the tree
proves every path contradicts the 255 omission budget. The full search
generator is not needed or trusted for this argument.

Replay:
```sh
python3 check.py
python3 -O check.py
sha256sum certificate.tsv
```

Expected: 4062 explicit nodes, 12187 cost-pruned children, maximum depth
18. The checker also rejects a missing row, a malformed row, and an
attempt to reuse the certificate at the false 256 budget claim. It
independently tests propagation on seven boundary masks with elementary
deletion/adjacent-shift graph closure. `generate.cpp` gives the original
deterministic search and explores all partitions only for selecting useful
queries; exhaustive query generation is not a correctness dependency of
`check.py`. Its per-block closure truncation is used only after at least
256 members are already forced and it does not occur in the checker.

## 4. Equality, including before shifting

`extremal.tsv` uses the same deduction tree with omission budget 256.
Every branch is either pruned at ≥257 omissions or terminates at the
single `W` leaf, which the checker accepts only when the forced omissions
are **exactly** those of the weighted witness. There are 6472 explicit
nodes, 19413 pruned children, depth 20, and one witness leaf. The checker
also rejects two incorrect witness masks.

This classifies **all** extremizers, not just shifted ones. Any extremizer
has no empty set by the 358-omission bound. It is an upset by maximal size.
Perform nontrivial shifts until fixed (the index-weight sum strictly
decreases), preserving size and the matching condition. We have proved
that the resulting shifted extremizer is the weighted family.

Now reverse one shift (S_{ij}) with i < j, assuming its output is a
weighted family with two heavy vertices. Any output of a shift is fixed
by that shift (each two-element orbit is empty, full, or contains only
the left-shifted singleton state). If i and j have the same weight, each
orbit in the weighted family is empty or full, so its preimage is unique.
If j is heavy and i is light the output is not fixed: take the other
heavy vertex b and compare the pairs `{j,b}` and `{i,b}`. Thus the
only nontrivial case is i heavy and j light; let b be the other heavy
vertex. Among orbit pairs of sets containing exactly one of i and j, an
orbit can be toggled in the preimage precisely if the remaining set has
weight two. These remainders are `{b}` and the pairs of ordinary
vertices distinct from i and j. In the preimage there is one selected
pair from the `{b}` remainder, and one selected triple per ordinary
two-vertex remainder. Any selected triple that chooses the opposite
vertex from the pair is disjoint from the pair. The remaining eight
vertices split into two four-sets; all four-sets are fixed, since both
members of every four-set orbit occur. This would give a four-matching.
Consequently the choices all agree with the selected pair, and the
preimage is weighted with heavy vertices either `{i,b}` or `{j,b}`.
Reverse all shifts to conclude.

To regenerate both trees (optional):
```sh
g++ -O3 generate.cpp -o generate
./generate > certificate.tsv
g++ -DCLASSIFY -O3 generate.cpp -o generate_extremal
./generate_extremal > extremal.tsv
```

## 5. Formal scope and prior art

`Kleitman13.witness_noFour`, `Kleitman13.witness_card`, `Kleitman13.obstruction_sound`,
`Kleitman13.transfer_prefix`, and `Kleitman13.forced_omission` build on Lean 4.33.1 with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Axiom footprints contain only
`propext`, `Classical.choice`, and `Quot.sound`. `Kleitman13.normalize` now proves the unrestricted extremal normalization in Lean, including cardinality-preserving removal of the empty set and matching-preserving shifts. Exact replay of the concrete upper and equality trees remains computational, not integrated in Lean.

The problem and nonuniform matching convention are those of
[Kupavskii–Sokolov, arXiv:2511.21628](https://arxiv.org/abs/2511.21628).
Their range (n ≤ 3s) does not directly contain ((13,4)).
The upper-bound results for large matching size in
[arXiv:2605.06389](https://arxiv.org/abs/2605.06389),
[arXiv:2607.25611](https://arxiv.org/abs/2607.25611) and
[arXiv:2612.09792](https://arxiv.org/abs/2612.09792) do not directly
supply this finite upper bound. The lower witness is an instance of the
known weighted family, not a claim of a new construction.
