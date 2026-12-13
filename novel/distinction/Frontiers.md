# Memory under expected progress and noisy readout

**Status.** Lean 4.36.0, Init only. Run bash check.sh for compilation, leanchecker replay and the public axiom audit. These are mathematical models. The repository's Comparator and literature-priority questions are separate.

## Revised ranking

The ranking prioritizes sharp results with a control case that changes the conclusion. The experiments use a constant public display unless stated otherwise. There are k positive labels and N positive transitions. The experimenter knows the horizon. Dimensions and alphabet sizes count different physical resources.

1. **Expected progress with perfect final readout.** A symmetric classical finite Markov system with pure starts needs 2k states. A coherent plane rotation uses k+1 coordinates for every prescribed finite horizon. Orthogonal frames gaining on one bounded score require at least k+1 dimensions. The coherent margin decreases with k.
2. **Noisy label readout.** For three labels the optimal minimum success is 1/2 for one classical bit with private randomness, and 2/3 for the real two-dimensional trine. A shared uniform trit removes the gap. The average criterion alone gives no such advantage.
3. **Time readout.** Distinguishing the visit as well as the label restores a multiplicative bound, even with errors. Merely increasing the expected score does not imply visit readout. The earlier deterministic theorem derives visit separation under its stronger hypotheses.

## Classical model

ClassicalCost.lean and Tradeoff.lean use a time-homogeneous positive support relation. Exact terminal decoding means no possible terminal state for one label is possible for another. Symmetry transports each seed to any other, preserves positive edges and sends nonseeds to nonseeds. The numeric probabilities need not be symmetric for the lower bound.

Take the highest-scoring seed. Positive expected gain at the first step forces some successor above it. That state is outside the seed set. Transport gives every seed an outside successor. Two seeds cannot share a successor since they could then follow an identical continuation to the deadline. This gives 2k distinct states. See expected_cost, improving_edge and doubling. The normalized rows use rational probabilities and rational scores.

For equality store the label and one flag. Initially low, the flag rises on heads of a fair coin and then stays high. After n steps the low probability is 2^(-n). The score is the high probability, strictly increasing at every finite step. The support, within-label rows, update, symmetry, readability and expected progress are checked separately. The flag may stay put on an individual step. This is why the exact deterministic countdown theorem does not apply.

## Coherent model and its limitation

Rotation.lean constructs a rational plane rotation (a,b) by a Cayley parameter D=16(N+1). It proves that the squared second coordinate increases for the first N steps. Quantum.lean stores k coordinates x and one coordinate y with squared norm

    Σ x_j² + y²/k.

The transformation rotates (Σ x_j,y) and distributes the change of sum equally across the k labels. Differences between label coordinates remain unchanged. The initial states are the standard label vectors. The score y²/k is the weight on the auxiliary coordinate. This one transformation is fixed throughout the experiment. The terminal orthogonal basis depends on the prescribed deadline. No claim is made of one unitary that increases forever or one decoder that reads the label at every unknown time.

The files verify a linear isometry, orthogonality at every time, orbit covariance under relabeling, and strict score increase. For the usual real inner product replace y by y/√k. The map then acts by plane rotation on the uniform label direction and extra axis, and fixes the orthogonal complement. This change of coordinates and complexification are written interpretations. The formal proof uses rational coordinates with a weighted inner product.

Frames.lean proves a rational orthogonal frame has row squared masses at most one by projecting a coordinate vector. Capacity.lean and Tradeoff.lean prove that for two normalized frames with row caps, a common diagonal score in [0,1], and minimum gain g,

    d ≥ k + k g.

Indeed the final score summed over labels is at most the sum of the scores across coordinates. Apply the same bound to the complementary initial score. The two upper budgets total d, while the lower total is at least k+kg. Thus dimension k+1 allows gain at most 1/k per label. The rational standard-coordinate lower theorem and weighted rational construction are separate Lean statements. The same trace argument applies on paper to ordinary orthogonal or unitary frames in a measurement eigenbasis. General complex channels and arbitrary mixed inputs have not been formalized.

## Imperfect recovery

Noise.lean and Capacity.lean prove that the sum of correct probabilities of k messages is at most d for a classical alphabet of size d. For 1 ≤ d ≤ k a deterministic code attains d by favoring d messages. Tradeoff.lean proves the same upper bound for rational unit input vectors and finite sums of rank-one tests with diagonal budgets. These average bounds do not imply a minimum guarantee for every label.

Trine.lean checks both worst-case limits. With two classical decoder rows, each row can give probability strictly above half to at most one of three labels. Private encoder mixing cannot fix the third. For the two-dimensional construction, the rational coordinates use dot product xx′+3yy′. The three normalized vectors are (1,0), (−1/2,1/2), (−1/2,−1/2). The tests are two-thirds times squared overlap. Positivity, completeness, and success 2/3 are checked. The converse quadratic_limit uses positivity on a perpendicular vector to bound each success by its effect trace. The total trace is at most two. Shared randomness changes the resource model. With the same random trit at encoder and decoder, omit one label and transmit the other two exactly. Each label succeeds for two of three trit values.

Finally visit_cost assumes one decoder for the pair (visit,label), with abstention allowed and mean success at least p at each visit. It proves d ≥ m k p for m visits to the same visible symbol by summing the disjoint output budgets. This is a decoder assumption. It has not been deduced from expected progress.

## Next question

For fixed k, N and a prescribed positive score increase δ per step, determine the least dimension for one repeated symmetric rotation or a more general unitary. The trace inequality gives d ≥ k(1+Nδ) by telescoping. It does not show that a single repeated update can attain this throughout the trajectory.
