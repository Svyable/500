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

## A3. Exact maximum 30 over all splits, for every known core

Remove the balance restriction. A *lift* of a core appends one
coordinate: the 27 core words receive new symbols 0/1 according to an
arbitrary split mask `M`, and `t` added words receive new symbol 2 with
length-nine projections `Y`. Equivalently, deleting the symbol-2 class
of a length-ten code and erasing the coordinate leaves exactly the core.
The conditions on `(M, Y)` are exactly: (1) `M` is a proper colouring of
the conflict graph `G_y` for every `y` in `Y`; (2) every pair `y,z` in
`Y` triffers with every core word on the old coordinates; (3) every
triple in `Y` triffers on the old coordinates. Core triples already
triffer, so (1)–(3) are necessary and sufficient.

`all_split_replay.cpp` exhausts this sector: all 19,683 suffixes, every
proper colouring of every bipartite conflict graph (all component
orientations, no popcount restriction), candidates grouped by split,
and every subset of every candidate list tested against (2) and (3).
Splits with no candidate admit `t = 0` only. The exact census:

| Core | (split, candidate) incidences | Splits with a candidate | Splits attaining `t = 3` | Balanced max additions | All-split max additions |
|---:|---:|---:|---:|---:|---:|
|1|2,583,846|2,165,022|26,352|2|3|
|2|1,606,470|1,377,786|9,600|2|3|
|3|1,187,274|1,044,306|6,480|2|3|
|4|1,153,630|1,013,302|6,496|2|3|
|5|1,165,582|1,021,494|8,208|2|3|
|6|1,790,370|1,622,664|8,658|2|3|
|7|1,235,370|1,084,206|8,304|2|3|
|8|1,204,638|1,060,536|6,558|2|3|
|9|1,900,962|1,627,020|9,720|2|3|
|10|1,489,710|1,314,234|1,848|2|3|
|11|1,814,994|1,587,438|972|2|3|

Every core also has maximum candidate count exactly nine over all
splits. Hence, per core — not only over the union — the balanced maximum
is exactly 29 words and the all-split maximum is exactly 30 words. No
lift of any of the eleven cores, under any split, reaches 31; in
particular no length-ten code of size at least 31 has a coordinate whose
symbol-class deletion leaves exactly one of these cores. This does not
improve the unrestricted bounds `31 <= T(10) <= 40`: the known 31-word
code simply has no such shortening, and unlisted cores are untouched.

Attainment is at the unbalanced profile `(8, 19, 3)`. Cores 1–10 share
split mask 7755 (bit set = new symbol 0) with added suffixes
4622, 8014, 14343; core 11 uses mask 5590 with suffixes
4734, 6318, 14454. `Cover399.lift30_all` kernel-checks all eleven
30-word lifts (size, distinctness, bound, profile, exact projection,
all triples), and `verify_lift30.py` rechecks them independently from
the literal core data, with a duplicate-word falsifier control. The
upper bound remains an exhaustive C++ result, not a Lean proof of the
search; attainment is Lean-certified. No priority claim.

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
audits standard axioms, replays the balanced and all-split exhaustive
searches, independently verifies the eleven attaining 30-word lifts
(also under `python3 -O`), and replays the modules. No registry
submission or literature priority claim. Exact-head CI status must be
checked before calling the new Lean endpoint certified.
