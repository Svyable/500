# Atlas #476: the exact online endgame

After every row but the last is frozen, write one linear functional per output column: inserting a vector into the missing position gives the determinant of that column. Their coordinate rows form a matrix L.

- Every possible incoming basis admits a final placement **iff** det L is nonzero. The positive direction takes a nonzero term of the determinant of the evaluation matrix. The negative direction uses a nonzero common-kernel vector as one row of an invertible input matrix.
- If det L is nonzero, an opponent who sees the frozen board can reveal the ordered dual basis. Its evaluation matrix is the identity, so the identity is the **only** valid placement.
- Thus even an otherwise winning irrevocable strategy cannot withstand a single adversarial veto imposed in the **last** round; this contrasts with the second-round robustness in PRs #55 and #61. This does not retract either second-round theorem or settle unrestricted Rota.

The readiness criterion follows also from Eren Ercan's stronger matching-rank identity in the introduction of [arXiv:2612.11136](https://arxiv.org/abs/2612.11136); see his Theorem 34 for an extension to matroids, also using dual points. The common-annihilator attack already appears in §4 of [Bollen–Draisma](https://arxiv.org/abs/1312.5953). The scope of the separate result here is the explicit unique-placement/one-veto boundary. No priority claim is made.

The two board endpoints of `LastRound.lean` refer to actual column determinants and do not assume nonsingularity of the frozen board in advance.
