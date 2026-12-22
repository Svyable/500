# The free-angle packing plateau

Pack k² axis-parallel unit squares together with one square of side b whose
angle is free. Let k≥2 and let q be a nonnegative integer with q≤k+1,
q²≤2k+1 and 0<b≤q. Then the exact minimum side is

    k + min(1, b/√2).

In particular, with sixteen aligned unit squares, the exact side is 5 for
every b between √2 and 3. For k=2j(j+1), j≥1, the plateau continues exactly
to b=2j+1: we have 2k+1=(2j+1)², and a larger b at side k+1 would violate
the area inequality. The area endpoint sentence is a paper corollary,
not one of the audited Lean endpoints on this branch.

**Book proof.** The sliding-probe bound for any prescribed angle is
k+min(1,b/(cos θ+sin θ)). Since cos θ+sin θ≤√2, this gives the claimed
lower bound at every angle. If b≤√2, the matching 45° crossing construction
of the [scaled theorem](https://github.com/Svyable/500/tree/5d112b303999973f02b5cc63851ceb65ade532af)
attains it. If b≥√2, use an ordinary (k+1)×(k+1) grid. Reserve a q×q
corner, put the extra square in that corner with no rotation, and put
k² unit squares in the remaining cells. There are enough cells because
(k+1)²−q²≥k². Touching boundaries is permitted.

For any allowed b, one can take q=ceil(b), provided q≤floor(√(2k+1)).
The result does not concern layouts permitting all the squares to rotate.
Priority for the general plateau is unconfirmed. This branch extends the
standalone snapshot and should not be merged as-is into main.
