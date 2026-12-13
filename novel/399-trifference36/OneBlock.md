# The one-block problem

Fix the nine words H = (a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b) over F3.
Subtracting the first word of code36.txt identifies its first block with H.
A 37-word code containing H needs 28 further words. This remains open.

## What Lean proves

Reflection.lean proves a general statement for a subtraction-closed trifferent family B. If v separates from every pair in B, then B union (v-B) is trifferent. Translate the two original words to reduce a mixed triple to the candidate test. Reflect through x ↦ v-x for the other orientation. Anchor.lean checks the actual H, including closure and trifference, and specializes this theorem. The formal statement uses functions Fin 11 → Fin 3.

OneBlock.lean checks population counts on the digit masks of Closure.lean. There are 51,408 words passing all seed pairs. It checks all 30 two-block pool sizes, including 16 zeros. Each step of weight combines adjacent equal-width counters in disjoint lanes. The bitset interpretation and symmetry classification are written or computational. No Lean upper bound on T(11) is asserted.

Run with Lean 4.36.0 in this directory.

    export LEAN_PATH=.
    lean -DwarningAsError=true -o Code36.olean Code36.lean
    lean -DwarningAsError=true -o Closure.olean Closure.lean
    lean -j1 -DwarningAsError=true OneBlock.lean
    lean -DwarningAsError=true -o Reflection.olean Reflection.lean
    lean -DwarningAsError=true Anchor.lean

## Exhaustive exclusion of eight in any other parallel class

    python3 orbits.py > representatives
    g++ -O3 -march=native -std=c++17 parallel.cpp -o parallel
    ./parallel < representatives > results
    grep -c '^done ' results

The first and fourth coordinates determine a unique translation in H to normalize a candidate to zero in those positions. Thus 51,408 candidates give 5,712 nonempty candidate cosets. Global negation and permutations within each of the four groups of repeated linear forms preserve H. Sorting within groups and minimizing over signs and translations gives 30 representatives. Translation by H can put any missing member at the representative. In a full block designate any member as missing for the seed. The search can add it back.

For each representative the seed has 17 words. Enumerate every word passing all seed pairs. Two candidates are adjacent if they separate with every seed word. A solution requires a clique of size 20, also passing all internal triples. Each recursive step intersects with the new vertex's neighbors and removes candidates failing with that vertex and an earlier addition. Greedy independent color classes bound clique size on every prefix. Branch on the last selected vertex in color order until fewer than the required colors remain. Exit 1 indicates a possible witness to check, exit 2 a size guard. All 30 completed with exit 0, totaling 9,751,437 nodes. Hence a solution has at most seven per other coset and must meet at least four others. This exclusion is computational.

## Seven-word slices

Translate one omitted member to the representative. The other differs by one of four nonzero directions up to sign, since interchanging the two omissions reverses their difference. This gives 120 indexed cases before any further symmetry reduction. Run python3 seven.py 8 for an eight-second limit per case. The committed seven-results.txt lists representative, direction index, pool size and completed node count or OPEN. The corrected full enumeration finished 75 cases and timed out on 45. Timing varies by machine. Even excluding all 120 would leave solutions using at most six words in each other coset.
