# Excluding two six-word classes at length 11

Let H be the nine-word anchor in Anchor.lean. A 37-word trifferent code containing H cannot take six or more words from each of two other cosets of H. It also cannot take seven from one and five from another. These are exhaustive computational exclusions, conditional on no unproved extremal bound. They do not exclude 37 in general.

| Fixed additions | Normalized rows | Indexed seeds | Largest remaining pool | Recursive search nodes |
|---|---:|---:|---:|---:|
| 6 + 6 | 360 | 568430 | 1134 | 3023001 |
| 7 + 5 | 120 | 282744 | 660 | 1077764 |

## Why the enumeration suffices

1. Translate the original block to H. Use the 30 first-class representatives from orbits.py as in OneBlock.md. Only that first class is normalized. A coset contributing more words than requested can be restricted to the requested subset for seeding. Omitted words may be added back.
2. Translation by a member of H preserves H and the chosen coset. It permutes the nine positions by adding in the two coordinates of the parameter space. Three omitted positions have 12 translation types. Two have four. Six.lean checks the permutation and three-omission coverage directly. The second class is unrestricted, so the translation costs no generality.
3. Enumerate the 5712 candidate cosets by zeroing coordinates 0 and 3. The nine translations of the representative have the same eligibility against H. A whole first coset together with H is trifferent by Anchor.lean. Filter the pool against all pairs in H plus the chosen first subset. For every possible second class, enumerate all eligible subsets of the required size. Test their internal pairs against each fixed word. Their internal triples separate by translation from H. No class is reused because the chosen first class has fewer unselected members than the required second subset size.
4. Intersect the pool with the cached constraints of each second word against the initial seed and of every pair of second words. This accounts for every pair of the 21 fixed words. Any solution still requires 16 additions. Pool members are distinct and none can repeat a seed word.
5. Connect pool vertices if they separate with every seed word. At each recursive step greedily partition candidates into independent sets. If the prefix has fewer colors than the required clique size, it cannot contain a solution. Branch in reverse color order, deleting each considered vertex from later branches. Upon inclusion, intersect with its neighbors and remove every candidate failing a triple with the new vertex and any earlier addition. Thus every solution is visited or ruled out by a necessary condition.

The indexed seeds are not counted up to isomorphism. Results files give the first representative, omitted mask, viable second classes, viable subsets, maximum remaining pool and recursive node count. A row can have zero nodes if every pool has fewer than 16 members.

## Consequences

Combine the 6+6 exclusion with the prior eight-word exclusion from OneBlock.md. The largest outside occupancy is at most seven and every other occupancy is at most five. Four other classes therefore give at most 27 additions. Both former five-class profiles are impossible. The 7+5 exclusion further implies that seven in one class forces at most four in every other class. Six.lean derives the six-class lower bound and the exhaustive six-class profiles from these external inequalities. Neither the C++ search nor its connection to the Lean hypotheses is kernel certified.

## Replay

Use GNU C++17 with libstdc++, Python 3 and core Lean 4.36.0 in this directory.

    python3 replay-six.py
    lean -DwarningAsError=true Six.lean

For a manual run, pipe the output of orbits.py into the compiled Six.cpp binary with argument 66 or 75. Sort the output lexicographically before comparison. Exit 1 signals a potential witness, 2 or 3 a capacity guard, 4 a mode error. The Python replay also lowers the target to 36 for one control and checks the resulting words independently over all triples.
