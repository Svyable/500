# Reflection costs in one-edge graceful growth

**Theorem.** If a history ending with m edges uses c reflections and
has final maximum degree at most D ≥ 1, put a = D(c+1). Then

    m ≤ a(2a+1).

In particular a path requires at least (√(1+8m)−1)/8 − 1 reflections.
Both [degreeBudget and pathBudget](Solution.lean) start from the
[actual operations](Target.lean) and allow even disconnected intermediate
graphs. The degree hypothesis counts endpoint occurrences directly.
There is no assumption on earlier degrees. This lower bound concerns the
growth rule. It leaves the unrestricted Graceful Tree Conjecture open.

## Proof by charging endpoints

Fix K. At the start and after each reflection assign rank i an additional
credit (K−i)₊, and give zero another m. Reserve these credits even for
future ranks through m. A reflection transports existing credits with
their vertices and leaves future ranks fixed. Thus the total is at most
(c+1)(m+K(K+1)/2). Write F for the accumulated credit at a vertex.

An edge uv of length d contributes (d+K−F(u)−F(v))₊. Reflections cannot
increase this sum. In step t the new spoke contributes zero. Any exchanged
edge with lower endpoint i contributes at most d+i ≤ t because its
credit is at least K−i. So the final sum is at most m(m+1)/2. The
lengths alone already sum to that value. Consequently

    mK ≤ D(c+1)(m+K(K+1)/2).

Taking K = 2a proves the theorem. [Tax.lean](Tax.lean) implements
the argument. The independent path proof counts the credit at each
path vertex at most twice without assuming a degree certificate.

## The last reflection

[Clock.obstruction](Solution.lean) proves [Bound](Target.lean). Finish with
a path of n edges plus k leaves at one arbitrary vertex, m = n+k.
Let q be the number of edges at the last complement, or zero if none.
Then

    m(m+1) ≤ (6k+12)m + 2q².

In particular the [rooted construction](../477-growth) cannot dispense
with extra leaves while retaining its no-complement rule. It needs
n ≤ 5k+11 even with the root freely chosen. For k=0 the last complement
must satisfy 2q² ≥ m(m−11). A final complement can always be dropped
when only the shape matters.

## Proof

The initial q-edge state needs only the weight sum q(q+1)/2 and ranks
bounded by q. Each further step appends (0,t) at size t and replaces one
edge by one of equal length, possibly itself. Thus even the no-move case
is included. Tail ignores connectivity and allows repeated lengths at
the start. Every genuine history after its last reflection qualifies.

Charge an edge away from zero its larger rank. Edges touching zero are
free. Initial charge is at most q². Each step increases charge by at most
t, as the new spoke is free. Hence twice the final charge is at most
m(m+1)+q². The weight sum is exactly m(m+1)/2.

Twice the larger rank equals the endpoint sum plus the edge length.
Sum on the path. Losing the two endpoint contributions costs at most
2m, and making both edges at zero free costs at most 4m. Deleting the
extra leaves from the vertex sum counted twice and from the weight sum
costs at most 3km. Comparing gives the displayed bound. The formal
statement directly quantifies over the final path ordering, leaf ranks
and parent. It requires no translation from a tree recognition algorithm.

## Sharp cutoff without reflection

[paths.py](paths.py) exhausts orders up to the Lean cutoff. It stores
the lower endpoint for each length in increasing order. Try every
replacement and reject cycles. The number of zero endpoints cannot
decrease, so more than two excludes a final path. Exactly the positive
edge counts 1 through 6 succeed. This short finite part uses Python.
With reflection every path grows by repeatedly making the new endpoint
zero. [Control](Control.lean) checks a graceful 12-edge path excluded
by the unreflected inequality.

Run `bash novel/477-clock/check.sh` with Lean 4.36.0 and
`python3 novel/477-clock/paths.py`. The statement comparison uses a
generated challenge template. No unrestricted counterexample follows.

## Stronger bound in the final half

[Clock.late](Solution.lean) proves that for every r ≥ q with r ≤ m ≤ 2r+1,

    m − r ≤ 3k + 6.

Take r = max(q,⌊m/2⌋). For an unpadded path of at least 13 edges
the last complement must occur at size at least m−6.

Call a rank or length high if it exceeds r. Charge an edge its number
of high endpoints, plus one for high length, minus two for a spoke to
a high vertex. This is always nonnegative. A high length forces the
lower endpoint to be at most r, so the charge is at most two. An
appended spoke costs zero. At most m−r exchanges can add positive
charge, giving a total at most 2(m−r). There are at least m−r high
lengths, since every step above r contributes one and preserves the rest.
The path contains at least m−r−k high vertices and at least m−r−k high
lengths. Its two ends cost at most two incidences and at most two path
edges touch zero. Hence its charge alone is at least 3(m−r−k)−6.

The initial state in both statements stores each edge in increasing
order. The ledger uses only the bound on its larger endpoint.

## No fixed number of reflections suffices

For a path with m edges grown using c complements,

    m+1 ≤ 13 · 7^c.

[Clock.actual](Solution.lean) proves this for History by applying
[Clock.transport](Bridge.lean). Track the identities
of old vertices across reflections. At a prefix with s steps remaining,
erase the s new vertices from the final path order. The resulting order
of old vertices is a path on the prefix labels. At most s edges in it
bridge erased intervals. Of the other edges, at most s were absent at
the prefix, because each growth step can install at most one new edge
between old vertices. Complementation transports both endpoints and
does not change incidence. This gives the permutation and common edges
of Near, with at most 2s missing edges. Take prefixes just before each
complement and at the finish. Each intervening segment starts from a
graceful labeling and hence satisfies Tail, giving Blocks c m 0.
The history even permits disconnected intermediates. Each step appends
the maximum at zero and moves at most one edge of the same weight.
Choosing the new edge itself unchanged accounts for an idle move.

[Clock.limit](Solution.lean) proves the full inequality for Blocks c m s
with the additional factor s+1 on the right. The high-rank score loses
at most two per missing edge, and the count of high lengths loses at
most one. Thus a block ending at m with s steps remaining has at most
6(s+1) steps in the last half. If it begins before the midpoint,
m ≤ 12(s+1). Otherwise moving back across it multiplies s+1 by at most
seven. This proves the recurrence for arbitrarily many complements.
It does not preclude paths, which can use a complement at each step.
