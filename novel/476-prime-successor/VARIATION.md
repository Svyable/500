# A one-cell proof of the signed swap identity and a half-square veto bound

This branch builds on bf085fa and the proposed integer identity in [Swap.md](Swap.md). The proof below uses independent row and column permutations directly. The final counting step improves the p(p+1)/2 target by (p+1)/2 choices when p ≥ 5. AI-assisted. No claim of priority or optimality.

## The variation

Take two independent arrays R and C on the same finite square. Each row of R is a permutation and each column of C is a permutation. The code stores C transposed. Give the pair the product of the signs of these line permutations. A test is any predicate on the two arrays, including arrays with repeated symbols.

For distinct x,z sum the weighted test over all pairs and all ways to change one z to x in R. The sum is zero. In each fixed row there is exactly one z. Exchanging x and z in that row before making the change gives the same modified array with opposite weight. The column variation changing one x to z in C also sums to zero. Thus the two variations have equal sums. See [balance](Ward.lean).

Require agreement everywhere outside a marked two-by-two block. Inside the block prescribe

$$R=\begin{pmatrix}x&y\\y&x\end{pmatrix},\qquad
C=\begin{pmatrix}x&y\\y&z\end{pmatrix}$$

where x,y,z are distinct. At a cell outside the block the variations agree term by term since both require the original entries (z,x). Neither can produce a marked y. At the lower right the row variation counts the aligned Latin pattern Q with diagonal x,z, while the column variation counts the intercalate I with diagonal x,x. At the upper left only the row variation contributes, giving a mixed pair with original diagonals z,x in R and x,z in C. Thus [I] = [Q] + [mixed] in signed mass. See [block_sum](Block.lean).

For a mixed pair, swap the marked positions in both marked rows of R and in both marked columns of C. These four transpositions preserve the weight. They leave all exterior cells fixed and produce the same block in both arrays, with rows (y,z) and (x,y). This is Q in reversed row order. In even order a global row swap also preserves the sign. Since aligned pairs are exactly Latin squares, [I] = 2[Q]. See [mixed](Twist.lean) and [intercalate_law](FullVeto.lean).

The existing [swap_balance](Intercalate.lean) sums out the last symbol and removes first-row pinning over the integers to yield nW = 2M. In characteristic p with n = p+1, this gives W = 2M. The original quadratic bound follows for every odd prime.

## Recovering the extra choices

Let p ≥ 5. Normalize the transition to B and put D(x,i) = B(x,i)B⁻¹(i,x). Let S be the signed support and C(x,i) the permutations in S sending slot i to label x. By the two-slot identity and W = 2M, if x ≠ y, i ≠ j, and no member of C(x,i) sends j to y, then D(x,j)+D(y,i)=0.

Fix a nonconstant row x. If deleting any one slot i leaves a nonconstant row, choose two remaining slots with different values. The images of C(x,i) at those two slots cover every label except x by the preceding identity. Thus each fiber costs at least ⌈p/2⌉ = n/2 and summing over all n slots gives n²/2.

Otherwise the row is constant with value a except at a single slot q. Fix i ≠ q. If some y ≠ x has D(y,i) ≠ −a, each of the p−1 slots outside {i,q} must receive y in some member of C(x,i). Their witnesses are distinct. If no such y exists, every y ≠ x must occur at slot q because D(x,q) ≠ a. Thus the p fibers outside q contribute at least p(p−1) ≥ n²/2.

Finally, if every row is constant, the inverse identity and n = 1 in the field give D = 1 everywhere. A fixed pair of distinct slots then realizes all ordered distinct labels, more than sufficient. See [HalfSquare.lean](HalfSquare.lean).

A nonzero score gives an online winning continuation. Hence one may ban fewer than n²/2 whole permutations of the second basis after seeing the first two bases. At p = 3 the original guarantee is six choices. No subsequent veto, general matroid theorem or other rank is asserted.

Run `bash novel/476-prime-successor/check.sh` from the repository root.
