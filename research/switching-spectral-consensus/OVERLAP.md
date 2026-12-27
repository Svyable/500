# Overlap-sensitive switching contraction (held candidate)

Stacked on independently green #509 at `567c86a291cfac7e2a698509a96bd2e6a3a829e9`, which
remains immutable. The exact time-triangular feedback formula is obtained
by applying each current incidence row to the telescoped past update. The
paid gradient at time r is charged only for actual incidence overlap with a
later row e. Its strictly lower block Gram matrix has squared Frobenius
norm Ω = Σ_{r<t,e,f} w_te w_rf ⟨b_te,b_rf⟩².

Weighted finite Cauchy–Schwarz and the same Young lemma from #509 yield
frozen energy ≤ ((1+s)+(1+s⁻¹)η²Ω)*paid energy. This composes the exact
block loss proved in #509. The adaptive theorem takes the minimum of the
two independently valid tariffs, not any uncontrolled heuristic. This
extension uses only the loss cap for the overlap tariff; the uniform one
also uses the instantaneous quadratic cap.

The 3-vertex alternating path has Ω=1, uniform M²*triangular=4, improving
its certified squared contraction 7/8 to 7/9 (actual optimum 1/4 is already
in #509). Two repetitions of a perfect matching on six vertices followed
by the disjoint bridging matching give Ω=20 > 12 for exact cap M=2.
Both comparison directions are therefore needed with a spectral upper
cap. The overlap tariff is no worse with the cruder total-edge-weight
upper cap. No novelty claim; this is an AI-assisted quantitative adapter
from classical switching consensus, credited in #509.

No main merge or registry action.
