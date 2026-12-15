# Erdős 30 Sidon one-band demand — exact scale

**NOT SOLVED.** No epsilon below `2√2/3` in the `N^{1/4}` coefficient
claimed. PR #28 retired two-band weighting to one-band demand excess,
stated as `η√N` at unspecified width. Scale audit (Lean
`excess_identity`, `eta_sqrt_exceeds_supply`): at width `W ~ t√N`,
near-ceiling `k = √N + cN^{1/4}` supplies demand excess only
`t(2cN^{1/4} + c^2) = O(N^{1/4})`; an `η√N` excess there is
coefficient-strength and cannot be the profile-forcing target. The
correct flip is excess `Ω(N^{1/4})` at `W ~ √N` (equivalently
`Ω(√N)` at `W ~ N^{3/4}`) with error `o(N^{1/4})`. Singer perfect
difference sets saturate from below (checker census p=13, 43:
short pairs `= W` at `W = √N/2, √N`, deficit `O(t^2)`), so demand
must come from profile forcing, not occupancy alone.
