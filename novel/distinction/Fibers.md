# Which finite orders produce this distance table?

**CLAIM under the repository convention.** The results here concern labelled partial orders. The old connected graph test remains a useful sufficient test. The new search is necessary and sufficient without a connectivity assumption. Its cost can be exponential. No priority or external Comparator claim.

## One integer per point

Let D be an integer metric on a nonempty finite set X. Let L list the labels once each, and fix any reference label o. The inverse theorem also allows positive integral weights through repeated entries of L. Counts below then include multiplicities.

For a candidate order, P(x) and F(x) denote its inclusive past and future. Define the directed deficit and the clock by

$$
q(x,y)=|P(x)\setminus P(y)|+|F(y)\setminus F(x)|,
\quad T(x)=|L|+|P(x)|-|F(x)|.
$$

The original distance is D(x,y)=q(x,y)+q(y,x). The gap identity is T(x)+D(x,y)=T(y)+2q(x,y). In particular a missing comparison from x to y has two witnesses, x in the first difference and y in the second. Directed deficits are zero or at least two.

**Inverse theorem.** Search only the integers a(x) in the following sets, where r=D(o,x).

$$
a(x)\in\{0,r\}\cup\{2,3,\ldots,r-2\}.
$$

The interval is empty when its endpoints are reversed. Set t(x)=D(o,x)−2a(x). Define a relation R by t(x)+D(x,y)=t(y). Use R to compute q by the formula above. Accept the vector exactly when

$$
t(x)+D(x,y)=t(y)+2q(x,y)\qquad\text{for all } x,y.
$$

The accepted vectors are in bijection with the labelled orders producing D. Under this bijection global reversal acts by replacing each a(x) with D(o,x)−a(x).

**Proof.** In a realizing order take a(x)=q(o,x). Subtracting the gap identity at o yields t(x)=T(x)−T(o), so the order is recovered, and the equations hold. Conversely the equations imply t(y)−t(x)≤D(x,y). Equality is reflexive and transitive by the triangle inequality and antisymmetric by separation. Adding the equations in opposite directions gives precisely the required table. Setting x=o recovers the candidate row a, proving injectivity. Reversing the order interchanges both directed deficits. A self-reversing labelled order must be the antichain.

The number of trial vectors with no duplicate labels is bounded by the product of the domain sizes at the chosen reference. The off-diagonal factors are at most max(2,r−1). For unit weights this is at most (2|X|)^(|X|−1). Each trial can be checked in cubic time in the number of labels using a direct matrix representation. The search space is much smaller in the exponent than the 3^(n choose 2) independent pair assignments. This is a finite classification, with no polynomial-time or local characterization claimed.

### What is checked

* Atlas.lean proves the two inverse maps, the domain bound, the duality law and the fixed point criterion. It uses natural-number sums in place of signed differences.
* Search.lean implements the finite search, including the actual directed counts. `search_exact` identifies all its outputs. `impossible_iff`, `rigid_iff` and `ambiguous_iff` certify the three decisions. The input hypotheses are an exhaustive inventory and an integer metric. The number of list entries can overcount solutions if the inventory repeats labels. The membership and decision theorems are unaffected.
* Demo.lean exercises an impossible table, a single antichain, a reversible chain and the fifteen orders of the four-point equilateral table of distance four.
* classify.py is an independent implementation for unit weights. It checks the metric hypotheses, chooses a small search domain, applies the pair constraints incrementally, and centers the clock using the zero sum of predecessor minus successor counts. It outputs one inclusive future list per label in each realization. The empty table is handled separately.

## All six-state tables

Run `python3 classify.py --audit 6`. The reference generator in enumerate.py builds every labelled partial order by adding one point with admissible lower and upper sets. The inverse search receives only a matrix. For each table it must recover exactly the reference set of orders in both directions. Renaming labels allows reuse of an identical matrix result, with the expected orders relabelled accordingly.

| Labels | Orders | Distinct tables | Distinct searches after caching | Tables with more than two orders |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 |
| 2 | 3 | 2 | 2 | 0 |
| 3 | 19 | 10 | 4 | 0 |
| 4 | 219 | 100 | 14 | 4 |
| 5 | 4,231 | 1,961 | 50 | 130 |
| 6 | 130,023 | 61,682 | 370 | 3,010 |

At six labels the multiplicities are 1 table with one order, 58,671 with two, 2,835 with four, 120 with six, 30 with eight, 15 with twelve and 10 with twenty. Thus 117,343 labelled orders are unique up to reversal and 12,680 are ambiguous. The new search recovers the 51,403 unique orders missed by the earlier sufficient test. The counts are computational. The general correctness of the Lean algorithm is proved independently of them.

## The obstruction survives connectivity and the absence of twins

For m≥2 take the labels A, B, Z and m pairs (lᵢ,rᵢ). Use precisely the strict arrows A→Z, A→rᵢ, B→rᵢ, lᵢ→rᵢ. Now exchange every lᵢ with its partner rᵢ while keeping all labels fixed in the distance table. This changes the order and keeps A→Z, excluding global reversal.

Both comparability graphs are connected. The three hub and marker coordinates together, and each matched pair of coordinates together, have unchanged contributions to every distance. In the common table the distances are as follows.

| Pair | Distance |
|---|---:|
| A,B | 5 |
| A,Z | m+2 |
| B,Z | m+5 |
| A to either member of a pair | m+4 |
| B to either member of a pair | m+3 |
| Z to either member of a pair | 6 |
| Matched pair | 4 |
| Same side in distinct pairs | 6 |
| Opposite sides in distinct pairs | 8 |

For m=2 or m≥4 every pair of distinct labels can be distinguished by distance from a third point. The case m=3 has twins B and Z. Switch.lean, PairTable.lean and Twin.lean prove the family, its exact metric, the absence of twins and the exception. The two switched orders are isomorphic by relabelling. The obstruction concerns recovery on fixed labels, even though no individual transposition preserves the table in the twin-free cases.

For an example that survives arbitrary relabelling as well, take four labels and compare a star with three leaves to a complete bipartite order with two minima and two maxima. Both orders are connected and every nonzero distance is four. Their comparability graphs have different degree sequences. This last comparison follows by direct counting and is included in the finite search.

## A single extra initial state resolves every table

Adjoin a new least state b below all old states. It adds one common coordinate to all pasts, leaving every old distance unchanged. Its new row reads

$$
D'(b,x)=1+T(x).
$$

Thus the old order is determined by the equality D'(b,x)+D(x,y)=D'(b,y). The row carries a measurement for each label. It is not a single orientation bit. This intervention assumes that the added state is known to be least.

Allow integer readings h(x)=D'(b,x)+e(x). If the spread max e−min e is below two, the exact directional test becomes

$$
x\preceq y\quad\Longleftrightarrow\quad h(x)+D(x,y)<h(y)+2.
$$

A true comparison has zero gap before noise. A false one has gap at least four. Common offsets cancel. At spread two, opposite orders on two points with distance two have probe rows (2,4) and (4,2), both compatible with readings (3,3). This is a sharp worst-case guarantee for recovery of the directed order. It assumes that the old table is exact.

## Replay

Run `bash check.sh` from this directory using the pinned Lean toolchain. Run `python3 classify.py --audit 6` independently. For an individual table try `python3 classify.py '[[0,2,4],[2,0,2],[4,2,0]]'`. Each output line represents one order.
