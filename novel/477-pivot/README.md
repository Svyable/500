# Adjacent side paths by one exchange

Start with a reachable tree of q edges. Its active vertex has rank zero.
Add a side path of length a there, advance **one** spine edge to a new
active vertex and give that vertex a side path of length b. The new
active vertex finishes at zero. No other vertices are added.

[Pivot.adjacent](Solution.lean) gives this history whenever

    floor(b/2) = floor(a/2)  or  floor(b/2) = q + ceil(a/2).

The first option works regardless of the prefix. In particular one
can prescribe any finite sequence of adjacent pairs (2k or 2k+1,
2k or 2k+1), choosing k independently per pair and either length
independently within a pair. Between pairs advance the spine by any
positive number of ordinary append-and-reflect steps. With one such
step the branch vertices are consecutive. Start with a singleton
or any reachable prefix. The second option also permits very unequal
arms, e.g. q=3, a=2 and b=8 or 9.

## The move

Each ordinary step appends the maximum at zero and reflects all ranks.
Two such steps translate every old rank by one. From a state with Q
edges a vertex of rank x therefore has rank

    x + k/2                         for k even
    Q − x + floor(k/2) + 1          for k odd

after k steps. Append a path of b+1 edges by these steps, reserving the
first edge of length Q+1. In the very last step before reflecting, move
that edge to (b+1,Q+b+1). It keeps length Q+1. After reflection it joins
the newest vertex zero to rank Q+1. When that rank belongs to the chosen
old vertex the cut separated the whole fresh path from the old tree,
and the replacement joins the two components. For b=0 just append.

This reaches the chosen old vertex precisely for b=2x or b=2(Q−x)+1.
First grow a ordinary edges from the original zero, set Q=q+a and
optionally reflect. The original zero can now have either rank
floor(a/2) or q+ceil(a/2). Substitution gives the two options above.
[Pivot.criterion](Solution.lean) proves necessity and sufficiency for
this particular relocation. Failure of both tests leaves other
histories open.

## Formal scope

[Target.lean](Target.lean) imports the edge-list operations of
[477-clock](../477-clock/Target.lean) via check.sh. History permits
disconnected intermediates. The construction uses leaf extensions,
reflections and a single reconnection. The cut argument above explains
tree preservation. Pivot.profile proves that the fresh vertices form
a path starting at zero, cover exactly the remaining ranks and leave
old incidence intact. Pivot.spectrum checks every weight. Pivot.attach
handles a prescribed old rank. Pivot.pair is the prefix-independent
case. Pivot.adjacent combines the history, rank and weight statements.
Iteration is by reusing the output history. There is no claim for
arbitrary arm lengths or all trees.

Run `bash novel/477-pivot/check.sh` with Lean 4.36.0. The comparison
uses a separate statement template. The negative control changes
(q,a,b)=(3,2,3) to (3,2,4), for which both orientations miss.
