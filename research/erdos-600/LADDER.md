# Clones and the quarter-density boundary

All targets use Svyable/500, branch research/erdos80-clone-ladder, research/erdos-600/Ladder.lean.
The module imports Gap from #316 (base 0f5c2cae2dee44e6490b7a1566d7611542f72c2c).
The source chain is Gap → Tensor → Count → Clone → Packing → Std, Lean 4.19.0.
Read A as twice the maximum edge count and r as one plus the book budget.
LeastLevel p q n r includes feasibility, so every difference below compares feasible orders.
Use positive p,q throughout. The propositions in Targets state questions only.

## Start with the quarter

For every n ≥ 57, the minimum book at density 1/4 lies between n/6 and n/6 + √n.
The theorem quarter_limit states the integer version. Whenever n ≥ max(57,36d²)
it produces the least level r with 0 ≤ 6(r−1)−n and d(6(r−1)−n) ≤ n.
Taking arbitrarily large d proves convergence. The arithmetic uses oriented counts.

**Upper bound.** Take two triangles, match their vertices, and put a separate
third vertex on each matching edge. Every template edge has a unique page.
Replace the top three vertices by independent sets of size a and the bottom
three by sets of size b. Use connector sizes h+1, 1, 1. Join classes completely
along template edges. The page count of each edge is the size of its third class.
For n=6t+3+h with 0≤h≤5 set a=t+s, b=t−s and choose the least s with s²≥3t+6.
Then 0<b≤a, h+1≤a and s²≤6t. The edge count is

    m = 3(a²+b²+ab)+(h+3)(a+b)
    4m−n² = 12s²−4t(h+3)−(h+3)² ≥ 0.

**Lower bound.** This is the classical book bound in the triangle-covered case.
For an edge e, let c count common neighbors and z count common nonneighbors.
Then z−c=n−d(x)−d(y). Sum over edges and use the degree square inequality
to get Σz≤Σc. For each triangle and each vertex, two adjacency bits agree.
Thus the sum of z+c over its three edges is at least n. Summing over triangles,

    n Σc ≤ 3 Σ c(z+c) ≤ 3B Σ(z+c) ≤ 6B Σc.

Here B is the book cap and Σc is positive. Lower.quarter_lower formalizes the count.
The inference at the boundary uses triangle coverage. Balanced complete bipartite
graphs show why that matters.

## Contracts and next lemmas by leverage

1. **Targets.Optimal k u.** pair_growth and heavy_edge imply half_cost.
   An edge has endpoint degree sum D≥4m/n. Cloning each endpoint k times
   adds k(D+k) edges. Two new pages on one edge in a single round would form
   a K4 with that edge. The argument iterates because projection preserves
   K4-freeness. When k>0, exact density preservation at the input density
   requires m=n²/4 and D=n, by subtracting the density target.
   Equality in the degree-square lower bound requires regularity when D is maximal.
   The unrestricted optimum needs control of saturated edges opposite the chosen pair.
2. **Targets.Above p q.** The triangle at 1/3 is the smallest positive covered graph.
   Two false-twin insertions give at most eight edges on five vertices, short of nine.
   K5 still meets the three-page cap. For an arbitrarily close obstruction take
   K(t,t) with a perfect matching in each side for even t. It is (t+1)-regular,
   all edges are covered and c=1/4+1/(4t). Two clones add at most 2(t+1)+1,
   strictly less than the required 2(t+1)+4c. A change of old edges is needed.
3. **Targets.Odd p q k.** three_density and offset_density give every offset j≥2
   for 9p≤2q. With P=2p and successive gains d,e,f, if f≤min(d,e) the last
   average forces qf≥P(n+2). Otherwise either both e,f exceed d, or d≥e
   and f exceeds e. The second case forces qe≥P(n+1). These alternatives
   give 2q(d+e+f)≥6Pn+9P. The minimal ladder 16→20→25→30 on orders 8 to 11
   misses the quarter by one edge. It bounds the inference from averages only.
4. **Targets.Pattern p q n len inc.** jump_shadow bounds each later signed
   difference after an initial rise. jump_deficit forces nΔ−2m<n/4 in every
   optimal witness before a rise of at least two. More than three quarters of
   vertices have maximum degree. Test rewiring among those vertices first.
   No periodic realization follows from inequalities alone.
5. **Targets.Vanish p q.** Below 1/4 the normalized limit zero follows from
   Fox–Loh for each fixed positive density. Monotonicity extends that limit
   to sequences tending to zero at feasible orders. quarter_limit handles the
   endpoint. The logarithmic lower bound below the endpoint needs a different argument.
6. **Targets.ExactRow n row.** small_exact proves book one at five feasible inputs.
   controls.py independently derives page counts via triangle incidence and
   common neighborhoods on all labelled graphs of orders 1 through 6.
   Cumulative maxima for positive caps through n−2 are [3], [3,6], [6,8,10],
   [6,12,12,15] for orders 3 through 6. The full table uses Python.
   The drop from 2 to 1 at density 1/5 from order 4 to 5 rules out monotonicity.
   Test whether strict drops recur infinitely often at that density.
7. **Targets.EditTarget.** The degree deficit controls jumps. For quarter stability,
   retain the slack in the last displayed lower-bound chain and classify edges
   with intermediate c. Passing to edit distance to an exact minimizer remains separate.
8. **Targets.GapPlan r and RatioPlan r, r≥2.** Plan only. Compare a heavy clone
   at order n−1 with a deletion loss at n using the same level r. A useful
   uniform estimate has to leave a growing surplus after deletion. For the
   ratio direction budget the reverse repair relative to A r n + 2.

## Verification and scope

Run bash check.sh in this directory. Both Python modes run before a fresh
warning-as-error compilation, dependency audit and independent kernel replay.
Re-run python3 package.py and the same check inside the resulting archive.
The repository workflow checks out the PR SHA and compares archive bytes.
Stop a lane on an equivalent existing result, record its source and use it as input.
No novelty or priority claim. No external submission.

Background includes Fox and Loh, [On a problem of Erdős and Rothschild on edges in triangles](https://www.math.cmu.edu/~ploh/docs/research/20110821-erdos-rothschild.pdf)
and the classical Edwards and Khadžiivanov–Nikiforov book inequality.
