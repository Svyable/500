# Restricted U-polynomial collisions in subcubic trees

Sven Hardy Benson (Svyable) · Lean 4.19.0 · Apache-2.0

For every cut budget $m$, there are two nonisomorphic trees of maximum degree three on the same number $v$ of vertices, with $v<8(m+1)^2$, whose ordinary uncoloured component-size multiplicities agree after deleting any number of edges from zero through $m$.

In particular, the minimum $\Phi(m)$ is strictly below the value proposed in [Aliste-Prieto, de Mier and Zamora, Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11) at 13, 14 and every $m\ge17$. The prediction for $m\ge2$ is $P(m)=6\cdot2^{m/2}-2$ at even budgets and $P(m)=9\cdot2^{\lfloor m/2\rfloor}-2$ at odd budgets. The latter is the paper's $18\cdot2^{\lfloor m/2\rfloor-1}-2$.

## Review targets

All names below are in `CutTwins.Release` in [Release.lean](Release.lean).

| Theorem | What to check |
|---|---|
| `quadratic` | For each natural m, an ordinary pair of order below 8(m+1)² |
| `eventual` | For each m ≥ 17, a pair meeting the quadratic bound and beating P(m) |
| `factor_gap` | For every r ≥ 0 and m ≥ 18+4r, the same pair satisfies 2ʳv < P(m) |
| `thirteen`, `fourteen` | 511 vertices against 574 and 766 |
| `seventeen`, `thirty_small` | 2,047 vertices against 2,302 and 196,606 |
| `sixtyTwo` | 8,191 vertices against 12,884,901,886 |
| `thirty` | Original 8,191-vertex witness at 30, retained for compatibility |

## Why every budget is covered

The existing `CutTwins.Graph.Painted.book_tower` gives order $8\cdot4^n-1$ and ordinary coefficient equality through $2^{n+1}-2$ cuts. Choose $n$ by $2^n\le m+1<2^{n+1}$. Then $m+2\le2^{n+1}$ and the order is at most $8(m+1)^2-1$. This is the step from the sparse sequence of budgets to every budget.

At 18 and 19 the quadratic bound is at most the prediction. Advancing two budgets doubles the prediction and adds two, while the quadratic bound grows by less than a factor of two. At 17 the actual level-four order suffices. For the quantitative gap, advancing four budgets multiplies the prediction by four and adds six, while the quadratic bound grows by at most a factor of two. Induction gives the claimed factor.

[Bridge.lean](Bridge.lean) closes both gaps with a swap before the last determinant and gives a smaller uniform quadratic ceiling. See the README for the proof. The original selected level gives 2,047 vertices at 15 and 16, above the predictions of 1,150 and 1,534. These checks prevent interpolating across a genuine gap in this construction. The proof leaves minimality, priority and Stanley's unrestricted conjecture open.

## Model and independent replay

`WitnessBelow` requires equal order, connectivity, acyclicity by peeling, degree at most three, unrooted nonisomorphism and agreement for every partition at every allowed cut count. Review [ORDINARY.md](ORDINARY.md) for the graph dictionary and removal of palette multiplicities. [README.md](README.md) gives the determinant proof. The underlying stack is [#297](https://github.com/Svyable/500/pull/297) and [#301](https://github.com/Svyable/500/pull/301).

Run `python3 release.py` here with Python 3 and the pinned Lean on PATH. The script builds in an empty directory, rejects warnings, audits the fifteen named targets including the tower, runs independent controls and writes `Stanley511.zip`. In the extracted directory run `sha256sum -c SHA256SUMS` and repeat the same build. The archive contains source and license with no cached objects. The finite controls exercise both parities through 4,096. The universal claims rely on Lean.

This is a review candidate. Publication Comparator, registration and external acceptance require separate evidence.
