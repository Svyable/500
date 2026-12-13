# First-four-coordinate relaxation, rank eight matching

NOT SOLVED: the unrestricted f(25;8,3) <= 591261 is not proved. This
extends PR #15's first-three-head relaxation only. Canonical pair rows
and shifted family conventions follow that package (Bence-Muk,
arXiv:2612.17085). The pattern x_e depends only on the first four sorted
coordinates of the 8-set e. There are C(21,4)=5985 heads, with tail
multiplicities C(24-last,4); the full variable count is 1081575.
A head triple of disjoint 4-sets has disjoint 8-set extensions iff for
each of its three sorted last coordinates t_i there are at least
4*(3-i) unused vertices greater than t_i (0-indexed i). This is the
nested Hall condition, sufficient by greedy filling from the largest
threshold to the smallest.

Local solver: scipy 1.17.0, numpy 2.3.5. S+P optimum 615850 (26519 rows);
30,000 valid matching cuts -> 606470; another 30,000 -> 591261.
The exact independent checker accepts a rational dual of denominator 8,
objective 4730088/8=591261, 5833 nonzero rows (3639 S,1800 P,394 M).
The generated JSON on the local run had SHA256
e6fe11e57a10edc282db11dfb699e8a2d693de41297a5d03808f4e8635eb447a.
The star attains the value. A different exact dual is equally acceptable.
No trust in the floating-point optimum: the checker re-enumerates pair
rows, validates every matching row and domination row, and computes an
integer upper bound with positive-part slack:
  R(w)+sum_e max(0,D*cnt_e - A_e(w)) <= D*591261.
The checker rejects target-1, negative weight, invalid matching and
reversed shift. The generated certificate is preserved in the CI artifact
(not vendored in this commit). Dual.lean formalizes the real-valued weak
duality lemma; pending CI at creation. The exact numeric rows are checked
computationally, not by Lean.

Reproduce: compile pair_heads.cpp and separate.cpp with g++ -O3;
run ./pair_heads > pair_heads.txt, python generate.py, then
python -O check.py certificate.json. The generator is heuristic only;
the exact checker is authoritative for this scoped LP. A beating full
fractional witness must depend on the fifth or a later coordinate.
Next flip: a full lifted dual or a genuinely tail-dependent feasible
witness; a further head restriction alone is not the full theorem.
