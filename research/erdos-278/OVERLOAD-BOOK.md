# Exact fixed-excess kernel for congruence covering

Let p≥1 and 0≤k≤p. Consider p+k positive moduli p·m_i, where each
m_i>1, the m_i are pairwise coprime, and gcd(p,m_i)=1. No primality of p
or the m_i is needed. Sort the reciprocal cofactors w_i=1/m_i increasingly.

**Exact theorem.** Write the loss of a block of weights B as

    L(B) = sum_{i∈B} w_i - 1 + product_{i∈B}(1-w_i).

The maximum natural density of a union of one integer congruence class
for each modulus is

    (sum_i w_i - minimum total loss of a partition
                   of the first 2k weights into k fibers) / p.

The exact Lean declaration is
`Erdos278.Overload.exact_unordered_general_overload`:
it constructs the sorting permutation, a minimizing kernel assignment,
and proves attainment and the upper bound against **every** integer
residue assignment in the original natural-density language. Empty
fibers are permitted in the search; k=0 has one empty assignment.
There are exactly k^(2k) labeled assignments in the reduced search,
certified by `kernel_search_size`. Polynomial preprocessing and exact
rational evaluation therefore give a fixed-parameter search in k; this
is a mathematical complexity consequence, not a formal machine-time
bound. If p<k the original number of items is already less than 2k.

## Book proof

1. CRT decomposes the common-factor fibers. In a fiber containing B,
   the missed fraction is product(1-w_i). The total coverage is the
   sum of all weights minus the sum of overlap losses, divided by p.
2. Moving an item of positive weight w to an empty fiber strictly
   decreases loss if another item remains in its original fiber:
   the decrease is w times one minus the product of the remaining
   complements. Thus every optimal assignment fills all p fibers.
3. Each crowded fiber of size t contributes t-1 excess items; the total
   excess is k, so at most 2k items are crowded.
4. The derivative of block loss in a member of the block is exactly
   1 minus the product of the other complements, which is positive
   for a crowded block. Exchanging a lighter singleton with a heavier
   crowded member strictly improves loss. The strictly sorted weights
   therefore force **all** overlaps into the first 2k labels at every
   optimum.
5. The other p-k items are singleton fibers, disjoint from the kernel.
   The first 2k items occupy at most k fibers. Compress their occupied
   fibers injectively into k colors; the loss is unchanged. Conversely,
   any k-color assignment of the first 2k items extends by the remaining
   p-k singleton fibers. Both transports are proved in Lean, including
   the zero-excess boundary.

## Explicit two-excess phase transition

For p≥2 and p+2 independent cofactor weights, let a≤b≤c≤d be the
four smallest reciprocals. Ties and cofactor 1 are allowed here.
The exact maximum covered density is

    (sum_i w_i - min(ab+ac+bc-abc, ad+bc)) / p.

Either one fiber has at least three items or there are two different
fibers with at least two. Monotonicity of block loss reduces the lower
bound to the smallest three or four weights. Rearrangement makes
outside-in pairs optimal; explicit assignments attain both candidate
losses. When a>0, one triple wins iff d≥b+c-bc, with equality iff
d=b+c-bc. Both directions use the original integer congruences.

* Moduli {6,10,14,22}: 82/231, only 3+1 optimal fiber shapes.
* Moduli {10,14,22,26}: 1207/5005, only 2+2 optimal fiber shapes.

## Evidence and scope

This extends the previous Kraft-capacity result (#414) into genuine
overload. It is not an unrestricted solution of Erdős #278. The
common-factor multipartition mechanism is in Stijn Cambie,
[arXiv:2508.18270v2, formula (3)](https://arxiv.org/html/2508.18270v2#S2).
The coprime separation principle has also been developed by Michael
Schroeder ([2026 preprint](https://doi.org/10.5281/zenodo.22874487), Theorems A/E, §§4, 13–14). His treewidth algorithm uses a different parameter: for p>1 the noncoprime graph in our family is a clique of order p+k, whereas our kernel has size 2k even when p is arbitrarily large. The kernel reduction and two-excess formula are the new
formalized refinements here; literature priority is unconfirmed.
The general hardness result for repeated moduli is not contradicted
by this fixed-excess independent-cofactor class.

Lean 4.36.0, Mathlib fc4f59e. All 34 named endpoints compiled with fatal
warnings; independent leanchecker replay required. Actual period
and natural-density bridges reuse pinned #414 and the credited
Spectrum.lean periodicity foundation. The Python tests enumerate
independent weight assignments, two opposing actual CRT examples,
and general kernel cases, in normal and optimized modes: 406 weight families / 891,898 assignments; 32 general cases / 45,808 assignments / 294 optimum kernel checks; 457,450 actual CRT residue assignments in total. Deliberately false phase inequality rejected.
AI-assisted; no priority claim.
