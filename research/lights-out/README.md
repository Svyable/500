# Lights Out: from a switching puzzle to a canonical vector

The diagonal solvability result is due to [Igor Minevich](https://arxiv.org/abs/1206.2973).
A quiet press pattern is in the kernel. Over F₂, each off-diagonal term of xᵀAx appears
twice, so xᵀAx equals x dotted with the diagonal. The diagonal is orthogonal to every
quiet pattern, hence reachable by symmetry. The Lean proof works directly with
the symmetric bilinear form and the range of its transpose.

## A second payoff: the parity of every solution

Write d = diag(A), choose Ac = d, and put t = dᵀc. All solutions have the same t:
adding k in ker(A) cannot change it because dᵀk = cᵀAk = 0. Put A′ = A + ddᵀ.
The form A′ is alternating, so its rank is even. The entire kernel comparison is
encoded by A′x = A(x + c(dᵀx)).

* If t = 0, any x in ker(A′) has dᵀx = cᵀAx = t(dᵀx) = 0. The kernels coincide.
* If t = 1, c is in ker(A′) but not ker(A), and every x in ker(A′) is in
  ker(A) or c + ker(A). Thus A′ loses precisely one rank.

Therefore dᵀc equals rank(A) mod 2. On an all-on board this is the parity of the
number of presses, fixed across every solution. The note does not claim priority.
The Lean target here includes the rank-one shift identity, alternation, and the exact radical/coset split, but
not the rank-parity corollary.

An independent exhaustive check of 33,867 symmetric binary matrices of orders zero through five checked all 66,634 diagonal solutions against the rank-parity rule.
