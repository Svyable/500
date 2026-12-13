# Length 11 and length 12, 13 December 2026

## Prior comparisons

Transpose the words into columns to obtain PHF(N;k,3,3), where N is the length and k the number of words. Walker II and Colbourn, [Perfect Hash Families: Constructions and Existence](https://www.researchgate.net/publication/240970475_Perfect_Hash_Families_Constructions_and_Existence), §6.3 Table 6, list 30 at N=11 and 36 at N=12. The live phftables.com site could not be accessed. [Kurz](https://arxiv.org/abs/2310.13563) determines the small exact values through length 9. The [Agentic Information Theory log](https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html) reports 34 and 36 on November 30 and explicitly asks for 35 and 37 on December 7. Both thresholds follow here. Searches under trifferent codes, 3-hash codes and perfect hash families found no earlier matching construction. This is a comparison with located sources, not a priority guarantee.

## Core Lean 4.36.0

    export LEAN_PATH=.
    lean -DwarningAsError=true -o Code36.olean Code36.lean
    lean -DwarningAsError=true Closure.lean
    lean -DwarningAsError=true Lift.lean

All pass. The only reported axiom is propext. Lift duplicates one word, tagging the copies 0 and 1 and every other word 2. Triples containing both copies separate in the new coordinate. All other triples separate in the original coordinates. This gives 37 at length 12 only.

Closure proves exact bitset identities. Here is the written interpretation. Dividing the all-ones mask by a run of 3r ones puts a bit at multiples of 3r since 3r divides 3^11. Multiplication and shift mark digit d at place i, where r=3^i. For two different digits the unique completing digit is 3 minus their sum. Union over coordinates gives passPair. Intersection over seed pairs gives the pool of all possible new words. Removing any whole nine-word block leaves exactly that block as the pool. In the greedy search a bit is taken only on a failing pair with both endpoints unused. The three threshold masks update from the old values, so each accepted edge increases its candidate's count once. The final mask for at least three disjoint conflicts is exactly the complement of the code. Thus any new word requires at least three deletions. The decoding argument is written, not a formal equivalence theorem.

## Exhaustive C++ results for code36.txt only

    g++ -std=c++17 -O3 two.cpp -o two && ./two < code36.txt
    g++ -std=c++17 -O3 repair.cpp -o repair && ./repair < code36.txt

Use GNU libstdc++. A witness exits 1. Both searches exhausted with exit 0.

* two.cpp fixes each pair of nine-word blocks, filters against all fixed pairs, then searches for 19 additions in increasing order. Graph edges require compatibility with every fixed word. The dynamic filter enforces triples among additions. Masks 3,5,6,9,10,12 leave 144,144,216,216,144,144 candidates. None works.
* repair.cpp considers every outside word. Each failing original pair needs one endpoint deleted. Branching on either endpoint and padding every cover to all supersets of size at most seven enumerates every feasible deletion mask. Per-word deduplication prevents double counting. The maximum outside pool sizes at zero through seven deletions are 0,0,0,1,3,6,14,22. Each sufficiently large pool is searched for a mutually compatible extension, checking every new triple. None reaches 37.

Consequently a 37-word family must omit at least eight originals and break at least three blocks simultaneously. These are computational restrictions relative to this seed. A separate negation-symmetric heuristic reached six failing triples, which carries no upper-bound implication.
