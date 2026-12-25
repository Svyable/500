# Switching spectral consensus — held research candidate

Motivation: Fiedler (1973), Algebraic connectivity of graphs,
https://doi.org/10.21136/CMJ.1973.101168; certified classical static theory in
https://github.com/formal-network-science/lean4-fiedler1973/tree/ba4c023817ef9b9a8e6021ead89b577588b3189e
(Apache-2.0; Lean 4.37.0-rc1; not imported into this 4.36 package).
Joint-connectivity and gossip energy arguments are classical. No novelty claim
for switching consensus or the estimate. This file is AI-assisted and no
automatic merge or registry action is authorized.

Actual update uses weighted incidence Laplacian BᵀWB. The quadratic form on the
aggregate graph is compared to the energy at the actual sequence of states
using a telescoping displacement ledger and a free Young parameter s>0.
The spectral upper caps are explicit, not assumed contraction:
q_t(x) ≤ M ||x||² and ||L_t x||² ≤ M q_t(x). For an ordinary symmetric PSD
Laplacian both follow from the spectral upper bound M. The initial state is
mean-zero; the update preserves it for usual graph incidences.

For m steps, B_m=m(m−1)/2, E=Σ q_t(x_t), C_s=1+s+(1+1/s)η²M² B_m.
The aggregate lower Rayleigh inequality gives λ||x0||²≤C_s E, and the exact
squared-loss identity gives η(2−ηM)E≤||x0||²−||xm||². Thus
η(2−ηM)λ||x0||²≤C_s(||x0||²−||xm||²). No instantaneous positive spectral
gap is required. For m>1 and ηM>0 the optimal s=ηM√B_m gives
C_s=(1+ηM√B_m)². The proof keeps s symbolic rather than assuming this
optimizer. Candidate until warning-fatal source and independent replay pass.

Exact client candidate: alternating the two edges of a three-vertex path at η=1/2:
each graph disconnected, aggregate gap 1, exact sharp squared energy factor
1/4 over two steps, versus the portable general bound 7/8.

The graph theorem discharges both spectral upper caps from the total edge weight via Cauchy–Schwarz. The optimum tariff is a separate theorem. Historical context: Olshevsky–Tsitsiklis (2009), https://doi.org/10.1137/060678324; Nedić et al., On distributed averaging algorithms and quantization effects, https://arxiv.org/abs/0711.4179. The finite-block certificate is not claimed novel.
