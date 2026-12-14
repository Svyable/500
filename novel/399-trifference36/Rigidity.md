# Three parallel blocks determine the completion

Proof Atlas 399, length 11. This is a computational classification for one fixed direction H. No general upper bound of 36 is claimed.

Take H to be the nine rows (a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b) over F3. Coordinates here are numbered from zero in increasing order of ternary significance. A block means a complete coset of H.

**Result.** A trifferent family containing three distinct blocks either equals their 27-word union or lies in a unique 36-word trifferent completion consisting of four blocks. In particular, a family containing three blocks and at least one additional word always extends to 36 and cannot reach 37. The maximum in this restricted problem is exactly 36. All 36-word examples in this class are isometric.

## Enumeration argument

Translate one block to H. Write the other two as x+H and y+H, in order. Normalize each representative by subtracting its unique row of H that agrees in positions 0 and 3. Throughout, the pool of a seed consists of all words that separate from every pair of seed words. It excludes seed words automatically since a triple with a repeated word fails.

1. Enumerate the pool of H over all 177147 words. Its 51408 words give 5712 possible first cosets. Permuting coordinates within each repeated linear form, and simultaneously negating all symbols, preserves H. The checker verifies that 30 first representatives have disjoint orbits covering these cosets.
2. For each first representative, take the pool of the two blocks. It is translation invariant under H. Multiplying the number of distinct second cosets in this pool by the first orbit size and summing gives an upper bound of 151872 ordered pairs. This step needs no sufficiency assumption about candidate cosets.
3. The checker validates all triples of each retained 27-word seed. It closes the ordered pair under the preceding coordinate operations, interchange of the two outside blocks, and (x,y) ↦ (−x,y−x), which translates by −x and relabels the anchor. Every generated pair therefore gives a valid seed. The disjoint union of 39 orbits has exactly 151872 members, attaining the upper bound. The 39 types refer to this specified group and labeling convention.
4. For each representative, compute its pool by testing every word against every seed pair. Exactly one orbit has a nonempty pool. Its 3456 ordered pairs each have nine possible new words forming a fourth coset. The checker independently tests all triples in the resulting 36-word family. Every extension must be contained in that family, so there is no ambiguity in the completion.

With H held fixed, divide by two to forget the ordering of the outside pair. There are 74208 maximal seeds of size 27 and 1728 extendible seeds. Each four-block completion containing H is counted six times among the 3456 ordered pairs because any two of the three outside blocks can be chosen in order. Thus there are 576 distinct completions containing H. This is a labeled count, not a count of inequivalent codes.

## Replay and scope

Run `node classify.cjs` in this directory. The checker uses integer coordinate masks, checks the enumeration and compares the generated Lean statements byte for byte. The search and reduction by symmetry are external to Lean.

Rigidity.lean contains core Lean certificate statements and proofs by kernel decision for the 39 specific pool computations and the explicit witness. The execution environment went offline before the Lean build could be confirmed. The file is unverified pending an exit-zero replay. Even a successful replay certifies the representative computations only.

    export LEAN_PATH=.
    lean -DwarningAsError=true -o Code36.olean Code36.lean
    lean -DwarningAsError=true -o Closure.olean Closure.lean
    lean -j1 -DwarningAsError=true Rigidity.lean
