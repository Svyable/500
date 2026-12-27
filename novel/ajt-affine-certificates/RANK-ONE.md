# Rank-one affine avoidance with prescribed aggregate

Independent follow-on to the coefficient/border package. No coefficient
or nonsingularity premise is needed here.

Let (A=D+uv^mathsf{T}) over a finite field of order (q\ge5), where
every diagonal entry of (D) is nonzero and the column functional (v)
has at least two nonzero coordinates. For any two prescribed exclusion
vectors (a,b) and **any prescribed scalar (t)**, Lean proves a vector
(x) such that (v^mathsf{T}x=t), every (x_i\ne a_i), and every
((Ax)_i+b_i\ne0).

The proof fills the remaining coordinates first. At fixed (t), each
coordinate excludes at most two values, so two active coordinates have
allowed sets of size at least (q-2). Their weighted affine images cannot
be disjoint because (2(q-2)>q). A common image supplies the two repair
coordinates at exactly the required aggregate.

The theorem applies even to singular (A). Its Lean consumer
`singularRankOne_client` treats the matrix [[2,1],[3,4]] over F5 with
determinant zero, uniformly over all offsets and aggregates.
`four_field_prescribed_failure` establishes that order four is
insufficient for a fixed aggregate: the two pairs of allowed coordinates
can be complementary after negation. This is **not** a counterexample
to ordinary affine AJT (the aggregate there is free).

The independent finite script tests all 8,000 weighted F5 pair grids of
size three, attaining exactly one witness in some instances, and all
3,125 singular example offsets/aggregates. It also verifies the exact
GF4 obstruction. These are controls, not premises.

The elementary counting strengthening (\ge(q-2)^{n-2}(q-4)) witnesses
for each fixed aggregate follows on paper by counting all assignments of
the remaining coordinates and intersection cardinalities; it is **not**
claimed as a Lean theorem here. Nor is the rank-one subfamily a proof of
unrestricted AJT. Mathematical context: Alon–Tarsi, Wang–Yang and
Wu–Peng, with sources in the parent README. No donor code copied.
