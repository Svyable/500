# Three classes of five at length eleven

Fix the nine-word H from Anchor.lean. A computational search excludes a 37-word trifferent family containing H and at least five words from each of three distinct other cosets of H. All five six-class profiles in Six.md satisfy this condition. Together with the earlier exclusions this requires at least seven occupied cosets outside H. Two classes of five alone remain open. The result is specific to this anchor or an isometric copy.

## A 5+5 lemma

Let A and B be the occupied parts of two different cosets, both outside H. If their sizes sum to more than nine, every pair x,y from the respective full cosets separates against every z in H. Indeed, x-A and y-B are subsets of H whose sizes sum to more than nine, so they share some t. The triple x-t, y-t, z-t belongs to the original code. Adding t preserves its separating coordinate. Five.lean proves this for actual words, with explicit distinctness hypotheses, and even permits unoccupied x,y. This conclusion concerns triples with an anchor word. It does not allow filling both cosets in an arbitrary larger family.

## Exhaustion

Run python3 replay555.py here with GNU C++17, libstdc++ and Python 3. The replay generates representatives, rebuilds TripleFive.cpp, compares all rows, then tests a known-positive target at size 36 by checking every triple. Argument 55 is the starting pair size. The solver also requires five in a third class.

1. Use orbits.py as in OneBlock.md to normalize one coset to 30 types. Translate by H to normalize its four omitted positions. FiveProfiles.lean checks the 14 masks cover all four-omission subsets. These operations preserve H and permute the other classes. Only the first outside class receives this normalization.
2. The initial H plus five words is trifferent by the reflection argument. Generate candidate cosets as in Six.md. A word must pass every pair of the initial seed. Enumerate all five-subsets of each eligible second coset. Check every new pair against the seed. Triples internal to one coset automatically separate. Intersect the cached masks for all new constraints to obtain R, the exact individual candidate pool against the 19 selected words.
3. Skip if R has fewer than 18 words. Otherwise group R by its original cosets, preserving enumeration order. A used class has at most four unused words. For every run of at least five, test every five-subset for pair compatibility with the seed. Add its words successively, testing every remaining word against every newly imposed pair. This gives the exact pool against 24 words. Omitted class members can still be selected.
4. Search for 13 unrestricted additions using the prefix-color bound and internal triple checks documented in Six.md. The positive control uses the same search with thresholds 17 and 12 and omission mask 480, with the first offset normalized using code36.txt. Exit 1 prints a candidate, 2 or 3 a capacity failure, and 4 a mode error.

The eight columns in results555.txt give representative, omitted mask, viable second classes, viable second subsets, largest pool after the second subset, tested third subsets following the size cut, largest pool after the third subset, and recursive nodes. The 420 rows cover 1,048,864 indexed second subsets, 12,460,336 indexed third subsets and 12,278,536 recursive nodes. The largest pools after two and three subsets had 1,520 and 261 members. Counts include symmetry repetitions.

## Formal scope

Run the following with Lean 4.36.0 in this directory.

    export LEAN_PATH=.
    lean -DwarningAsError=true -o Reflection.olean Reflection.lean
    lean -DwarningAsError=true -o Anchor.olean Anchor.lean
    lean -DwarningAsError=true Five.lean
    lean -DwarningAsError=true FiveProfiles.lean

The finite search is external. The Lean reductions take exclusion of three heavy classes as an explicit hypothesis. When a,b are the largest two occupancies, the prior eight, 6+6 and 7+5 exclusions give a+b ≤ 11. All other classes now have at most four members. Six outside classes would supply at most 11 + 4·4 = 27 additions. Seven outside classes require at least four classes of size at least four, since 11 + 4 + 4·3 = 27.
