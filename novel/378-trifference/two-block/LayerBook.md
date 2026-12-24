# Tilt the wallets, match the layers

**Sharp follow-on:** [Private ink pays twice](Rebate.md) removes the entire
q-word error from the adjacent-layer mixture endpoint; the earlier
weaker result below remains valid and independently replayable.

Let a trifferent code consist of distinct words with row, column, and ink
alphabets of sizes m,n,q. Write Q=q+1.

## Verified pincer

For integers r,d≥2 satisfying r+d=Q and
r(r−1)≥Q, d(d+1)≥Q,

    Q N ≤ r(r−1)m + d(d+1)n + Qq.

For simple projected cells (no two words with the same row and column),
the additive Qq term disappears. Both adjacent Boolean layers, and any
disjoint union of copies of them, attain the simple-cell bound exactly.

In particular, put L_k = binomial(q,k). With u,v≥0 let

    m = u L_(d−1) + v L_d,
    n = u L_(r−1) + v L_(r−2),
    N0 = u r L_(d−1) + v (r−1) L_d.

The exact simple-cell maximum is N0 and the unrestricted maximum lies
between N0 and N0+q. All q and both copy counts are quantified, not
enumerated. For positive scaling of u,v, the normalized gap tends to zero.
The unrestricted ternary *rate* problem Atlas #378 is not answered.

## Two wallets

The previously verified decoder forces local degrees x+y≤Q in the
retained core of a simple projected code. Price each edge at a row by
max(0,2r−1−x) and at a column by max(0,2d+1−y). If y=1 charge one
extra unit. The whole row can pay r(r−1); the whole column can pay
d(d+1), because consecutive integer roots trap a quadratic:

    p(p+1) − x(2p+1−x) = (x−p)(x−p−1) ≥ 0.

The edge pays at least Q, with extra unit for the retained private
column. Discarded words spend their own unused row or column. For general
(non-simple) codes, all words in multiply occupied projected cells have
globally private inks, so removing all of them costs at most q words.
No assumption of independent or disjoint collisions is needed.

Equivalently the adjacent supporting prices are α=r(r−1)/Q,
β=d(d+1)/Q, and for 1≤t<Q,

    α/t + β/(Q−t) − 1 = (t−r)(t−r+1)/(t(Q−t)) ≥ 0.

## Matching construction

Take a q-element palette. Each word is a partition of the palette into
a row set of size d−1, a singleton ink, and its complementary column
set of size r−1. The number of rows is binomial(q,d−1), the number of
columns binomial(q,r−1). Every row has r incidences and every column d.

If two words use equal ink, their rows and columns differ. A third word
sharing the row of one and the column of either has that same ink (the
common ink is outside both sets) and therefore equals an original word.
Thus the word family is trifferent. A disjoint copy needs no extra ink:
two words in the same component differ in at least one of row and
column, and the third word in another component differs from both there.
The neighboring layer (r−1,d+1) has the same tariff equality. Mix
any number of copies, with independent row and column labels.

The subset-incidence construction is classical; see Quinn and Benjamin,
*Strong chromatic index of subset graphs*, J. Graph Theory (1997).
Historical priority for this mixed-alphabet extremal formulation is not
asserted.

## Further written consequence (not the Lean endpoint)

For q≥3 define P_q(m,n) as the maximum of sum of nonnegative real
weights w_(r,d), w_R, w_C subject to

    sum w_(r,d)/r + w_R ≤ m,
    sum w_(r,d)/d + w_C ≤ n,

over the finite list r,d≥2, r+d=Q. The last two weights represent the
one-column and one-row fans, respectively. Then

    F(m,n,q) = P_q(m,n) + O_q(1)  (m,n≥1).

Upper bound: after deleting the at-most-q private collision words, retain
the shared core. Each core word of degrees x,y costs 1/x and 1/y; sum
fiberwise. Extend these degrees to a pair r+d=Q with r≥x,d≥y if both
are ≥2; otherwise use the appropriate fan. Discarded words each use
an unused private row or column. The resulting fractional weights obey
both budgets, so N≤P_q(m,n)+q.

Lower bound: reserve one row and one column for the two fans. Removing
one unit of each capacity decreases the LP optimum by at most 2q: trim
only weights that spend that resource, each consuming at least 1/q per
word. Round each layer weight down to a whole number of its fixed
incidence blocks. This loses at most the sum of the finitely many block
sizes. Round the two fan weights down to integers and realize each with
its own reserved center; disjoint union uses no new ink. This proves the
uniform bounded error (independent of m,n, for fixed q).

On the middle frontier the extreme points are adjacent degree tradeoffs;
the supporting equation above identifies their slope. At the two ends,
the fan rays take over. This is a written asymptotic theorem; the full LP
and rounding adapter have not been formalized here.

## Lean audit

- Tilt.wallet_degree (private internal declaration), adjacent_simple_cap,
  private_collision_budget, adjacent_cap.
- LayerBook.partition_separates, layer_card, incidence_card,
  incidence_valid, col_card, layer_realizes, sum_valid, copies_valid,
  adjacent_layers, adjacent_mix_pincer.
- The last named theorem combines attainment and the upper bound for
  every mixture, giving an exact maximum for simple projected cells and
  a uniform q-word gap for unrestricted codes.

No priority claim or Palomar submission. The previous five-color exact
result remains separately reviewable.
