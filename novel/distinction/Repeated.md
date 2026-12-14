# Repeated progress, recurrence and external memory

## Finite repeated unitary

Take k orthonormal starting vectors in dimension k+1, one fixed unitary U, one fixed score effect A between 0 and I, and N≥1 steps. Let δ be the smallest expected increment over all steps and labels. Measurement at a known deadline can read the orthogonal labels. There is no time-dependent score.

**Order of magnitude.** Summing gains over labels and steps gives kNδ≤1 by the one missing direction in the frame. For a lower bound use the same plane rotation as Quantum.lean. Let u be the normalized uniform direction of the k labels and w the spare axis. Use A = I/2 + (|u⟩⟨w|+|w⟩⟨u|)/2. Its eigenvalues on the plane are zero and one. Each label has expectation 1/2 + cos(tα)sin(tα)/k. Tilt.lean proves for a rational Cayley step

    1/[64 k (N+1)] ≤ δ ≤ 1/(kN).

The formal lower theorem is uniform_margin, with tilted_range verifying the scores along the constructed orbit. The upper bound follows on paper by telescoping the trace budget. The observable change avoids the quadratic first-step loss of measuring only the spare axis. In ordinary real coordinates, α=π/(4N) even gives δ=sin(π/(2N))/(2k) by taking differences. The trigonometric refinement is written.

**Exact attainment when k ≥ N.** Use coordinates 0 through k and cycle them forward by one with each application of U. Start with the k Fourier basis vectors on coordinates 1 through k, extended by zero on coordinate 0. Explicitly, label a has entries exp(2πiaj/k)/√k on j=1,…,k. The geometric series proves mutual orthogonality. Every label has the same coordinate probabilities: uniform except at its missing coordinate, which at time t is t modulo k+1. Use a fixed diagonal effect with entry max(N−j,0)/N at j. At each of the first N steps the omitted weight falls by exactly 1/N. Every individual label therefore gains 1/(kN) per step, attaining the trace bound. Cyclic.lean checks the exact modular sum and the ramp in units of 1/(kN). The Fourier realization is written. It requires perfect terminal recovery, not a single decoder independent of time or permutation symmetry of the label dynamics.

**Eventual strictness in fixed dimension.** If every step saturates for N steps then the missing direction's expectation falls by exactly 1/N every step. In a spectral basis of U, its first difference is a sum of at most d(d−1) distinct nonconstant exponential modes (d=k+1), since equal eigenvalues cancel. Adding 1/N gives a nonzero constant coefficient. A linear combination of m distinct nonzero exponential modes cannot vanish at m consecutive integer times unless every coefficient vanishes: the coefficient matrix is Vandermonde times an invertible diagonal matrix. Thus equality requires N ≤ d(d−1), and more precisely N at most the number of active nonconstant frequencies. This written bound leaves intermediate horizons open.

**Failure of equality for rank-one scores when N≥3.** Denote by v_t the missing unit vector after t steps and P_t=I−|v_t⟩⟨v_t| the label projector. The total score is tr(A)−⟨v_t,A v_t⟩. If δ=1/(kN), the latter expectation must fall linearly from 1 to 0. Hence A v_0=v_0 and A v_N=0. This alone does not force the rank of A. However the constant overlap of every shifted pair implies

    |⟨v_0,v_t⟩|² ≤ 1−t/N,    |⟨v_N,v_t⟩|² ≤ t/N.

These are upper bounds, so they do not force the two overlaps to sum to one. The following exclusion therefore **requires a rank-one score** or a two-dimensional system. For a rank-one effect, equality forces A=|v_0⟩⟨v_0|, hence the first overlap equals 1−t/N. Shift invariance makes the second equal to the first at N−t. Every v_t lies in the endpoint plane. Since v_0 and v_1 are independent and v_2 is in that plane, U preserves it. There the Bloch rotation reaches the antipode, forcing its axis perpendicular to the initial Bloch vector. Consequently p_t=1−|⟨v_0,v_t⟩|²=sin²(tα) and p_2=4p_1(1−p_1). Values 1/N and 2/N contradict this for N>2. Repetition.lean checks the last algebraic contradiction. General higher-rank effects are left open.

## Sharp qubit result

For k=1 and d=2, a unitary acts on Bloch vectors by a rotation. A fixed effect gives a constant plus a sinusoid of amplitude at most 1/2: decompose the input and effect into components parallel and perpendicular to the axis. The pure initial state and projective effect can both lie in the equatorial plane. Write the rotation angle as 2α with 0≤α≤π/2, reversing orientation if needed. Consecutive score differences are then of the form

    Δ_t = B cos(φ+2tα),     0≤B≤sin α.

For N≥2 and strictly positive differences, the N phases must lie in one open positive cosine interval after unwrapping. A jump of at most π cannot cross a whole nonpositive interval. Thus (N−1)α<π/2. One extreme phase is at distance at least (N−1)α from the center. Centering the phases attains the resulting bound with B=sin α. The exact optimum is therefore

    max_{0≤α≤π/[2(N−1)]} sin α cos((N−1)α).

The unique interior maximizer solves tan α tan((N−1)α)=1/(N−1) by differentiation and strict increase. For N=1 the optimum is 1. For N=2 it is 1/2. For N=3 write c=cos(2α). The squared objective is c²(1−c)/2, maximized at c=2/3, giving 2/27. The optimal gain is approximately 0.272166 versus the static ceiling 1/3.

The Bloch and trigonometric reduction and attainment are written. Repetition.lean checks the three-increment algebra over rationals given recurrence and amplitude hypotheses, including the factorization certificate and exact squared optimizer. It does not assert that the irrational optimizer itself is rational.

## Infinite time and the price of the environment

Return.lean proves that a bounded rational coordinate sequence with stationary squared distances admits arbitrarily close positive returns. A continuous nondecreasing reading must be constant. The proof uses finite integer bins, then applies the return argument to every sampled stride. For complex finite-dimensional unitaries the same finite-grid proof on real and imaginary coordinates gives the written extension. No positive margin assumption is needed.

[InfiniteChannel.md](InfiniteChannel.md) gives the corresponding channel analysis, where an auxiliary system is freshly supplied and discarded every step. A closed finite-dimensional isometry with a continuous readout cannot reproduce the increasing score forever. This is not a claim that all possible open models dissipate a fixed amount of thermodynamic entropy per step.

Fresh.lean gives a separate exact resource accounting for the absorbing flag that rises on the first head of a fair coin. A single uniform seed over M values can reproduce the survival probabilities through N steps iff M is positive and divisible by 2^N. Use nested initial segments of lengths M/2^t for survival at time t. The smallest uniform alphabet has 2^N values. Arbitrary seed weights need only N+1 distinct deterministic histories, since the rise can first occur at t=1,…,N or never. Assign weights 2^(−t) and 2^(−N) for the last outcome. The support theorem checks coverage and the uniform theorem checks divisibility. This concerns exact simulation by a pre-sampled deterministic seed. It is neither a lower bound on quantum Hilbert dimension nor an entropy of N bits for the nonuniform history distribution.
