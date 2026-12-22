# No uniform budget for changing old ranks

Written proof. Only the finite statements in Spec.lean are certified in Lean.

For every fixed K, there is a gracefully labeled tree of maximum degree
at most three and a vertex at which attaching one leaf admits a graceful
labeling, but every such labeling changes more than K old ranks after
deleting the leaf label and compressing. The new label is completely free.

Take b = K+1 in the [column family](README.md), fix d = 2b+1, and put
q = 2h−1, m = 2hd. Attach to L_(m/2), which is row h of column zero.
The coordinated construction guarantees existence. We prove the lower
bound for all sufficiently large h.

Suppose there are solutions along h tending to infinity moving at most K
old ranks. By the disjoint collisions, the new label c is within d
of 0, m or 2m. Pass to one of those cases. Divide labels and weights
by 2m. Write the radius of a point x as |x−1/2|.

Let S consist of the moved old vertices, and R of all old edges incident
to S. Both have bounded size. Pass to a subsequence fixing their finite
incidence pattern, the membership of the attachment vertex, and the
permutation of the old ranks on S. Take limits of old and new normalized
labels on S, its neighbors, and the attachment vertex. Outside S the
limiting labels do not change. The multiset of limiting radii on S is
preserved.

In the original labeling every edge joins opposite sides and its endpoint
labels sum to 2m−1 up to an error of at most d. Thus both endpoints
have the same limiting radius r and the edge has limiting weight 2r.
All vertices whose limiting radius is strictly between 0 and 1/2 have
degree two eventually, since only the first and last rows can differ.

**Cancellation.** The limiting multiset of new weights on R plus the
new edge equals the old limiting weights on R plus one extra value.
This value is 1 for an end insertion and 0 for a middle insertion.
Indeed, at an end only boundedly many untouched edges cross the cut,
since one side has at most d vertices and degrees are bounded. Cancel
all the other untouched edges against the old weights and pair the
exceptions with their old values, which differ by at most one unit.
The full spectrum has gained 2m. In the middle compare instead with all
old weights increased by one, leaving 1 over. All but boundedly many
untouched edges cross the cut, since the original labeling is bipartite
across the middle. Again the exceptional pairs have equal limits.

**Counting at a radius.** Process the finitely many positive old radii
of endpoints of R in descending order. Ignore higher levels once their
edges have retained their full weights and their slots have retained
their radii. Include radius 1/2 in the count even if it has no such edges.
Among the remaining old edges in R, only two new endpoints of radius r
on opposite sides can give weight 2r at the current maximum r.

Suppose s > 0 slots of old radius r lose that radius. Exactly s slots
of lower radius receive it. The lost slots are a proper subset of the
tree. In each connected component with v lost vertices, the v−1
internal edges and at least one boundary edge are lost from the old
level, all in R. Every such boundary edge had its other endpoint at
that same old radius. For 0 < r < 1/2 there are at least two boundary
edges per component by degree two. The receiving slots can create at
most s−1 edges at this level, since they induce a forest and none
were adjacent to an old slot of radius r. Consequently the net loss
is at least one at the top and at least two at any interior level.

For an end insertion the top requires one *more* edge than before.
Therefore no slot can lose top radius, and the new edge must have
weight 1 in the limit. Its old parent originally had radius 1/4 and
cannot acquire top radius. This is impossible.

For a middle insertion the new edge has limiting weight at most 1/2.
It cannot pay for any loss at the top. At interior levels it can pay
for at most one edge, so no radius can be exported there either.
With radii preserved at a positive level, any edge failing to retain
full weight now has weight zero. Such losses at an interior level
occur in even numbers. Indeed, the vertices switching sides there
form a subset of S of degree-two vertices, and exactly their boundary
edges lose full weight. The boundary has even cardinality by the
degree sum formula. Hence there is no loss at any positive level.
This justifies removing that level before continuing the count.

The parent's radius is therefore still 1/4. The new edge contributes
1/4 whereas the extra value from cancellation is 0. This final
contradiction proves the claim.
