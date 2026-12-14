# Infinite progress with label readout at every time

**Written theorem candidate.** The finite-dimensional channel argument here is not kernel-certified. Lean checks several separate reductions listed below. No literature-priority claim.

## Experiment

Fix k ≥ 2 labels. A label a selects an initial density matrix ρ(a,0) on a complex d-dimensional system. Apply the same channel Φ at every step. Take a channel to be an isometry V into system times a fresh finite auxiliary space followed by tracing out that auxiliary space. In particular this model permits discarded information. There are no additional retained records. Define ρ(a,n+1)=Φ(ρ(a,n)). One fixed effect 0 ≤ A ≤ I must have strictly increasing expectation for each a at every step, with no uniform positive margin. Readout is on a separate copy at a known time. It may depend on time and must succeed for every a,n with probability ≥ 1−ε. Arbitrary starts are allowed.

The candidate minimum dimension is

* 2k when ε=0.
* k when 0<ε<1/k.

The perfect case includes pure initial states. The upper construction for positive error uses nonorthogonal starts. It does not establish the same drop if perfect time-zero recovery is an additional requirement.

## Perfect upper bound

Use basis states (a,low) and (a,high). Keep the label and convert low to high with probability one half at each step. High is absorbing. This stochastic update is a channel: map each basis vector x to the sum over y of sqrt(P(y|x)) times the tensor of y with a separate environment basis vector indexed by (x,y). These images are orthonormal. Start low and measure the high projector. The expectation is 1−2^(−n). The label is always readable. ClassicalCost.lean checks the underlying rational chain.

## Perfect lower bound, including time-dependent decoders

Perfect recovery makes the k supports at each time orthogonal. Indeed, each POVM element acts as identity on its own support and as zero on the others, by positivity of the effect and its complement. Thus if d<2k some label has rank one at each time. The label may vary. The following two steps handle that quantifier.

### 1. Extract one label pure along an infinite arithmetic tail

Work in the finite-dimensional real vector space of tuples of Hermitian tensor squares, with

    z_n = (ρ(a,n) ⊗ ρ(a,n))_a.

There is one linear map F carrying z_n to z_(n+1), using Φ⊗Φ componentwise. For each a, the condition tr(ρ(a,n)²)=1 is the vanishing of a linear functional on z_n: use trace minus trace against the tensor swap on component a. This is exactly purity since eigenvalues are nonnegative and sum to one. The orbit therefore lies in a finite union of kernels K_a.

Here is an elementary finite-cover argument. Begin with the span of the orbit. If the orbit points inside the current span are covered by finitely many proper linear subspaces of it, replace it by those subspaces, discarding empty pieces. Recurse on dimension. The result is a finite cover by spaces W_i whose orbit points are not covered by any finite union of proper subspaces of W_i. Each W_i lies in some K_a, by applying this property to its intersections with the K_a. Also F(W_i) lies in a single W_j: intersect W_i with all the preimages F⁻¹(W_j), which together cover its orbit points. Pick one such j for each i. Start at a space containing z_0 and follow this finite deterministic map. Its indices eventually repeat periodically. Consequently there are a,t and p>0 with ρ(a,t+np) pure for every n≥0. This argument needs no assertion that the label pattern itself is periodic.

### 2. A pure orbit of a fixed channel cannot have perpetual strict progress

Replace Φ by Φ^p, using p fresh auxiliary factors per step, and start at that pure subsequence. Write its unit representatives as x_n. A joint pure vector with a pure system marginal factors as a product (expand in a basis beginning with the system ray; every other system component has squared norm zero). Thus for the isometry of this block channel,

    V x_n = x_(n+1) ⊗ e_n

with unit environmental records e_n. Phases can be absorbed into the records. Discard a finite prefix so the tail spans span{x_n:n≥j} have stabilized to the same space W of dimension r for every j≥0. They are nested, so only finitely many strict drops can occur.

**Record bound.** For every length L there are at most r distinct rays among the consecutive length-L product records E(n,L). Choose r indices n_i such that x_(n_i+L) form a basis of W. Their products with E(n_i,L) are linearly independent by applying the system dual basis. They therefore span the image of W under the L-step isometry. Express any x_(n+L) ⊗ E(n,L) in that basis. Applying any dual coordinate nonzero on x_(n+L) shows that E(n,L) is proportional to the corresponding basis record. Equality of product rays implies equality of each factor ray by taking the individual marginals.

Hence among the first r+1 starts there is a matching pair for every L. Some fixed pair i<j matches forever, since a finite family of unequal pairs would have a finite maximum first disagreement. The environmental rays from i onward are periodic with period q=j−i.

On the subsequence x_(i+nq), all length-q records have the same ray. Preservation of inner products by the q-step isometry thus preserves their absolute pairwise inner products after shifting both indices by one block. Equivalently the projector sequence is distance-preserving in Hilbert–Schmidt norm, since squared distance is 2−2|⟨x,y⟩|². In a bounded finite-dimensional space two terms are arbitrarily close by a finite grid. Shifting both indices backward gives a positive-time return arbitrarily close to the first projector. A continuous score increasing strictly at every step would stay at least its first positive increment away. Contradiction.

This proves the proposed 2k lower bound without requiring a fixed decoder or a symmetry hypothesis.

## Positive error

For d dimensions, any decoder with effects M_a has summed success ≤ Σ tr(M_a) ≤ d since each density matrix is bounded by I. Thus k(1−ε)>k−1 forces d≥k.

Take d=k. For label a choose any other basis index b, for example the cyclic successor. In the (a,b) block set

    ρ(a,n) = [[1−ε, ε 2^(−n)], [ε 2^(−n), ε]].

All other entries are zero. The initial matrix is the sum of (1−2ε)|a⟩⟨a| and ε times the outer product of a+b with itself. Use half identity, half complete dephasing in the label basis. An explicit isometry sends basis j to j tensored with (|fresh⟩+|j⟩)/sqrt(2), with fresh orthogonal to every label record. The overlap between different environment vectors is one half. Basis readout keeps success 1−ε forever. With u the normalized uniform vector, the fixed score I−|u⟩⟨u| has expectation

    1 − (1 + 2ε 2^(−n))/k,

strictly increasing at every step. The rate vanishes with ε, so the discontinuity does not survive an imposed uniform margin. If only purity of the starts is required, replace the initial off-diagonal ε by sqrt(ε(1−ε)); the same argument works.

## Formalization boundary

* Channel.lean verifies the deterministic component tail, matching-prefix argument and recurrence contradiction for conditionally isometric rational-coordinate paths.
* Return.lean proves finite-grid recurrence and constancy for nondecreasing continuous scores on bounded rational coordinates.
* Dephase.lean checks the rational density blocks, update, basis probabilities, score and the arithmetic lower bound assuming the decoder budget. The closed-clock theorem excludes a bounded distance-preserving realization with a continuous score.
* The complex linear subspace extraction, tensor record bound, isometry-to-channel interpretation, POVM trace bound for arbitrary mixed states and their composition into the theorem are written above. Earlier Lean checks of rational special cases do not supply these bridges.
