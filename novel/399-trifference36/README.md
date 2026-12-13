# 36 trifferent words of length 11

Take the four representatives in rows 1, 10, 19 and 28 of code36.txt.
For each, add all nine vectors over F3 of the form

    (a,a+b,a+2b,b,a,a+b,a+2b,b,a,a,a+2b).

The four cosets are disjoint. Every column is balanced because each linear form is nonzero. Each triple displays three different symbols in at least one position. Thus T(11) ≥ 36, equivalently a PHF(11;36,3,3). This improves the 34-word comparator at https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html . Priority across all perfect hash tables remains unchecked.

## Replay

Run from this directory with Lean 4.36.0 and Python 3.11 or newer.

    lean -DwarningAsError=true Code36.lean
    python3 verify.py

The core Lean checker follows Svyable/500 at 8dc92118ef4e7cded4e14ee53c414780f35c6831, novel/399-trifference-moment/TrifferenceMoment.lean. Digits run from right to left. Length, distinctness, range and the Boolean triple test are proved separately. The translation to the extremal function is written. Python reads the displayed words, checks the encoding against Lean and tests all triples for both outputs. Run with assertions enabled.

Python also checks all 177111 outside words per output. For each it greedily collects disjoint pairs that would fail with that word, stopping once the running minimum is reached. The minimum is 3 in each run. Every repair introducing an outside word must hit all those pairs. Hence any different trifferent family retaining 34 or more original words can only be a subset. This computational result does not prove that three deletions suffice.

## Discovery

    g++ -O3 -march=native search.cpp -o search
    ./search 11 9 4 5 > replay.txt
    diff replay.txt code36.txt

Seed 6 produces second36.txt. Equivalence under isometries is untested. The search changes one representative digit at a time, scoring triples through one orbit representative by translation symmetry. Its heuristic is unnecessary for verification. Use only the listed dimensions. The key change from the cyclic assignment of directions is zero-based coordinate 9, which repeats a instead of a+b. The direction multiplicities become 4,2,3,2.
