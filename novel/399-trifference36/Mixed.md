# Seven in one parallel class excludes six in any other

This extends OneBlock.md. All claims about search exhaustion here are computational.

    python3 orbits.py > reps
    g++ -std=c++17 -O3 -march=native Mixed.cpp -o mixed
    ./mixed < reps > raw && sort raw > replay
    diff mixed-results.txt replay

The columns are first coset representative, second omission index, number of eligible second cosets, number of eligible six-subsets, largest final pool and recursive nodes. All 120 rows completed. There were 188,496 indexed six-subsets across all rows. No symmetry-uniqueness claim is made for these counts.

1. Fix H and seven words in a distinct coset. As in OneBlock.md, normalize the two missing words to r and r+h, with h at index 1,3,4 or 5 in the order b outer, a inner. This costs no generality even if the original solution contains more than seven words in that coset.
2. Generate the 5,712 candidate classes via their unique representative with first and fourth digits zero. By translation every member passes H pairs. Filter each against the additional pairs of the 16-word seed. Enumerate every six-subset of each surviving class, requiring pair compatibility with every seed word. A triple internal to the class is automatically good because the class is a translate of H.
3. As each of those six words enters the seed, intersect the full remaining pool with every newly imposed pair constraint. Repeated words cannot survive. At 22 fixed words we need 15 more. Use the same greedy-color clique search with internal triple checks as parallel.cpp, without any restrictions on which classes supply those 15. The maximum pool was 585, below the size guard of 1024. Exit 1 signals a candidate, 2 signals the size guard. The completed search returned zero.

## Occupancy

The external inputs to Occupancy.lean are the eight-word exclusion and the seven-plus-six exclusion. The Lean arithmetic is conditional only on the stated list hypotheses. With 28 additions, if any class contributes seven then all others contribute at most five, requiring at least six occupied classes outside H. Otherwise every class contributes at most six and at least five classes are necessary. If exactly five classes occur, at least three contribute six. Thus the two possible sorted five-class profiles are (6,6,6,6,4) and (6,6,6,5,5). This leaves both profiles and more dispersed solutions open.

    lean -DwarningAsError=true Occupancy.lean
