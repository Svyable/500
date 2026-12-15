# Length-ten trifference: the missing 27-word cores

The unrestricted question is still open. Published T(9)=27 and ordinary
two-symbol shortening give T(10)<=40; the checked 31-word construction in
the sibling project gives T(10)>=31. The aim here is to remove the 40 case,
not to improve the previously certified 4 sqrt(2) envelope.

## A. Unconditional finite extension obstruction

Fix one of the eleven literal length-nine size-27 trifferent codes
listed in Appendix A of Sascha Kurz, *Trifferent codes with small lengths*,
arXiv:2310.13563, Examples and Counterexamples 5 (2024), 100139.
Source: https://arxiv.org/html/2310.13563#A1.
The appendix explicitly says these are currently known examples, **not**
an exhaustive classification. The integer data are copied as mathematical
facts with attribution; no original proof code is borrowed.

Append one coordinate, putting 13 core words in class A and 14 in class B.
For every possible suffix y in the third symbol class, construct its
conflict graph on the 27 core vertices: edge (u,v) iff u,v,y do not
triffer on the nine old coordinates. Every edge must cross A/B.
Consequently the feasible colorings of each graph are exactly the
orientations of its bipartite connected components. Count each y once
for every proper coloring with precisely 13 A-vertices. No restriction
on triples with two or three new words is needed.

The independent C++ exhaustive run gave:

| Core (appendix order) | Bipartite graphs | (suffix, balanced split) incidences | Maximum candidate suffixes per split |
|---:|---:|---:|---:|
|1|13203|116478|2|
|2|10803|63894|9|
|3|8301|50148|3|
|4|8275|47058|4|
|5|7947|42910|2|
|6|10665|164214|4|
|7|9123|57795|4|
|8|8718|54708|3|
|9|11637|93339|9|
|10|10863|89076|9|
|11|9963|114588|9|

All 216,513 core/suffix graph cases were exhausted. Thus none of
the eleven can acquire the thirteen additional distinct words required
for a 40-word code with a 13/14 core partition. In fact such a partition
admits at most nine additional candidate words, before further triple
constraints. This conclusion is a finite computer-assisted theorem;
the graph enumeration itself is not yet kernel-formalized.

## A2. Exact maximum 29 for the balanced known-core sector

For every balanced split with at least three candidate suffixes, build the
second graph on those suffixes. Its edge y,z means that y,z triffer with
every one of the 27 old projected words. Since two new words have the same
new symbol, this condition is necessary. Every three added words must
form a triangle in this second graph.

The exact replay checked the following numbers of splits with at least
three candidates, in appendix order:
0, 906, 24, 96, 0, 648, 294, 204, 1809, 1836, 3753.
All 9570 resulting compatibility graphs are triangle-free.
No three actual added words are therefore possible. The maximum is
at most 29, rather than the coarser 36 from candidate counts alone.

Attainment: in the second appendix core, give new symbol 0 to the
indices selected by the 27-bit integer 33312304 and symbol 1 to
the others. Give suffixes 1220 and 2404 new symbol 2. The resulting
29 distinct words pass all 3654 triple checks. See lift29 in
Covering.lean; the four attainment declarations check the exact
projection, sizes 13/14/2, distinct bounded words and trifference.
The upper bound is still an exhaustive C++ result, not a Lean proof
of the graph search. It is sharp over the union of these eleven
balanced-core sectors. It does not improve the unrestricted lower
bound 31, and says nothing about other splits or other cores.

## B. A simpler kernel-certificate route

For all eleven cores, every ternary mask of length nine has at least
five equal coordinates with some core word. There is also a mask whose
maximum number of equal coordinates is exactly five. Thus the covering
radius is exactly four.

The witness generator independently enumerates Hamming balls of radii
four and three. For each of the 19,683 masks it records one of the
27 actual word indices covering it, packed base 32 in 27 blocks of
729. The Lean checker reads every index, validates its range and the
five-agreement inequality, and proves the universal statement
`Cover399.all_known_cover`. The lower-radius counterexamples give
`Cover399.all_known_far`. The generated proof files are deterministic
and are compiled by the dedicated workflow; the generator is not
trusted as a proof oracle.

For a hypothetical 40-word code, the previously written shortening
and balanced-core analysis in `../399-trifference-moment/README.md`
forces profiles (13,13,14), pair tables ((4,4,5),(4,4,5),(5,5,4)),
and heavy-count moment sums 140 and 360. The already checked
`TrifferenceMoment.moment10` proves every heavy count is 3 or 4.
Deleting any coordinate leaves a mask of length nine. If its
projection contains one of the eleven covering cores, some original
word must have at least five heavy agreements, a contradiction.
The Lean endpoint `Cover399.no_known_core_under_moments` states the
exact moment premises and literal projection inclusion. Its isometry
version supplies the precise agreement-preserving identity and
inverse mask map. Relabeling and permuting coordinates preserves
Hamming distance, so the obstruction is invariant under equivalence.

This gives a second, much smaller certificate of the exclusion under
the moment premises, not a replacement for the independent graph
enumeration. The full derivation of the moment inputs from the actual
unrestricted code, and exhaustiveness of the appendix list, are not
formalized or asserted. If all extremal length-nine codes were
equivalent to one of the eleven, T(10)<=39 would follow from the
independent graph theorem and the published shortening bound.

**Remaining classification gap:** any hypothetical 40-word code must
have previously unlisted size-27 shortenings. Under the forced moments
they must have covering radius at least five. The 20 light-symbol
deletions give 20 such shortenings, not necessarily distinct
isomorphism classes. A proof that every size-27 trifferent code has
radius at most four (or a classification of the radius>=5 sector
excluding the required annulus) would close this route.

## Reproduce

`bash novel/399-covering-radius/check.sh` with Lean 4.36.0 installed.
The check compiles the merged moment donor, generic covering checker,
eleven generated finite certificates and the composed endpoints,
audits standard axioms and independently replays the modules and
integer calculations. No registry submission or literature priority
claim. Exact-head CI status must be checked before calling the new
Lean endpoint certified.
