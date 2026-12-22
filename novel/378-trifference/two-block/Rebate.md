# Private ink pays twice

The earlier adjacent-layer pincer gave the exact simple-cell extremum and
an additive q-word error for unrestricted codes. The new invariant removes
that entire error at every nonempty adjacent-layer mixture.

Let Q=q+1, r+d=Q, p=r−1, and suppose the wallet capacities
A=p(p+1), B=d(d+1) are both at least Q. Assume the row and column
alphabet sizes m,n are at least q. Then for every trifferent family,

    Q N ≤ A m + B n.

If a projected cell contains more than one word, the inequality is strict.
The adjacent Boolean layer constructions in LayerBook attain the bound.
In particular, for every u,v≥0 with u+v>0 the unrestricted exact maximum is

    F(u*C(q,d−1)+v*C(q,d), u*C(q,r−1)+v*C(q,r−2), q)
      = u*r*C(q,d−1)+v*(r−1)*C(q,d).

Here C(q,k) denotes a binomial coefficient. The result concerns fixed
three-coordinate mixed alphabets, not the asymptotic ternary rate problem.

## The rebate

Every word in a multiply occupied cell has a globally private ink. Delete
all h such words (h=0 or 2≤h≤q). The remaining simple code uses at most
q−h colors. Hence two degrees at any retained core edge satisfy
x+y≤Q−h. The same decoder works on the new palette.

Choose shifts i,j≥0 with i+j=h; each is zero or at least two. The new
row and column prices are

    max(0,2p+1−i−x),   max(0,2d+1−j−y)+[y=1].

Each retained edge still pays at least Q+[y=1]. Each wallet of original
capacity t(t+1) with a positive shift z≥2 drops by at least z+1:

    x * (max(0,2t+1−z−x)+[x=1]) ≤ t(t+1) − (z+1)

provided t≥2 and the right side is positive. For x≥2 with a positive
remaining price this follows from the old quadratic wallet bound
by subtracting xz≥2z. At x=1 the original capacity has enough slack
to pay the extra unit. At x=0 or when the price is truncated to zero,
the estimate follows directly. A zero shift preserves capacity.

For Q≥6 and h<q, shift the larger wallet by all h except for Q=7,h=5.
Writing t=max(p,d), t(t+1)≥Q+h+1 in all nonspecial cases:
if t≥4 it is at least 2Q; otherwise t=3 and Q≤7. Thus the new wallet
still has at least Q to pay discarded private-coordinate words.
The total saving is ≥(h+1)(Q−1)>Qh, paying for **every** deleted word.
For Q=7,h=5, split the shift as 2+3; the remaining capacities are
9 and 8, saving at least 3m+4n≥42>35. For Q=5, the earlier four-color
collision theorem gives N≤m+n<6(m+n)/5. If no words remain, N=h≤q,
and the conclusion is immediate.

The new result is exact on the lattice of adjacent-layer mixtures.
The row and column dimensions of every nonempty mixture are at least
q, because the four layers have strictly interior subset sizes.
No finite search or numerical witness is a premise of the proof.

## Svyable reusable move: private ink pays twice

Deleting a globally private symbol both removes an object and reduces
the resource alphabet required by the remaining decoder. Lower the
wallet intercepts by the saved palette count; the quadratic capacity
then drops more than the number of deletions. This is stronger than a
plain bounded-exception argument. The second payment must be justified
by the actual reduced-palette theorem, not counted as free slack.

The subset graph construction is classical (Quinn and Benjamin,
*Strong chromatic index of subset graphs*, 1997). Historical priority
for the present exact extremal formula remains unconfirmed.
