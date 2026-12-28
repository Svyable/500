# Sharper explicit coefficient for Erdős #539

Same zero-inclusive cofactor threshold and construction as #448. The proposed
stronger upper endpoint is h(n) ≤ √n exp((39/40)√log n) for n ≥ ceil(exp(40000)).
No claim of resolving the multiplicative-order gap or of first construction.

* The known ordinary-difference coefficient stays D ≤ (1/2)8^t. For W≥3
  the positive-difference coefficient starts at most 10/3; one suspension
  costs at most (10/3)^2+8<20. When t≥2, 8^t≤(4/25)25^t, closing the
  separate positive budget C≤(4/5)5^t under C'=C²+2D.
* At W≥100, the base size is at least (99/100)W³ rather than (1/2)W³.
  Suspension squares the size budget, hence |F|≥(99/100)^t W^(4t−1).
* Set x=(L+t/50)/(4t−1), W=ceil(exp(x)), L=log n. Use log 5≤33/20 and
  W≤exp(x+1/1000) at x≥12.
* Choose t a power of two with 13t/5≤√L<26t/5. The exact scalar cost is
  (413/250)t+2t(L+t/50)/(4t−1). Subtract L/2+(39/40)√L and multiply
  by 4t−1; the product of the two bracket slacks reduces the expression
  to ≤−0.112 t²+3.418t≤0 for t≥32.

Asymptotic accounting distinction: if c is the positive exponential base and
scale penalties vanish, the normalized excess is asymptotically
(log c)t/√L + √L/(8t). The optimal worst envelope on a dyadic bracket is
3√(log c)/4, obtained by choosing the bracket endpoints to equalize costs.
For the certified c=5 budget that envelope is approximately 0.9515 (not a
certified endpoint here); actual recurrence and geometry may admit still
better constants. This does not identify the true optimal h(n).

Credit Schmitt et al./ProofCouncil arXiv:2607.09474 Appendix A, and
Jaime Nistal for the lower side. The prior lower theorem stays unchanged.
Held draft pending exact-head certification; do not merge.
