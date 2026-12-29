# Frankl equality via residual families

Partial result only. For a union-closed family with all frequencies at most half, remove rows containing a half-frequency point whenever the remaining family still satisfies the cap. The size factors as 2^k times the size of a terminal face. At a terminal face of size m each balanced i has a j with more than m/4 rows containing j but missing i. For every member d containing i two such rows have the same union with d. The four-row Boolean square shows strictness is necessary. A terminal face may have no balanced point. Excluding all non-dyadic terminal faces remains open.

The reduction is independent Lean code. Compare anonymous constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451, ForMathlib/Combinatorics/SymmDiffClosed.lean (toggle injection), Christopher D. Long https://hexagonmath.org/pdf/2612.06645v1 (zero slice in Theorem 1), and Google DeepMind Formal Conjectures at 5428d8b6dacbc7b18abb878fea80989a572c3e66, FormalConjectures/Wikipedia/UnionClosed.lean (Apache-2.0). The local abbreviation reproduces their definition. No dependency on conjectural proofs.

Run lake update, lake exe cache get, lake env lean -o Frontier.olean Frontier.lean, then with the working directory prepended to the Lake LEAN_PATH run lean Audit.lean and leanchecker -v Frontier.
