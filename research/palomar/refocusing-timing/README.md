# Balanced refocusing timing — standalone comparison

This project compares nine precise statements in a Mathlib-only finite signal-control model. `Solution.lean` is byte-identical to [the independently replayed WaveLib proof](https://github.com/Svyable/WaveLib/blob/ca969660997f0f2ec77cc4fa9cef455674879dfc/WaveLib/Research/Refocusing.lean).
`Challenge.lean` contains the same definitions with nine theorem placeholders; there are no holes in the definitions or in Solution.

For n instantaneous sign reversals, nonnegative interval lengths l_i (i=0,...,n), boundary phases q_0=q_{n+1}=0, and q_{i+1}=q_i+(-1)^i l_i, the cost is the sum of the local integrals of squared phase. Total time is T=sum l_i. The optimum is T^3/(12n^2). The full gap is the weighted cubic defect divided by 12 plus interior midpoint penalties. The optimal lengths are T/(2n) at the endpoints and T/n in the interior.

**Scope boundary.** The CPMG equal-timing optimum under constant-gradient free diffusion is established prior art; this work formalizes the all-schedule optimization, exact gap, explicit witness and stability. It is not a derivation of the Bloch–Torrey PDE or a model of restricted diffusion, pulse errors or spin coupling. The final phase constraint matters: for one pulse at T/3 and final phase unconstrained, the first segment cost is T^3/81 and the second is 2T^3/81, giving T^3/27 < T^3/12 for T>0. The final phase is -T/3, so it is not a refocused echo. This last calculation is an explanatory dropped-premise guard, not an additional compared theorem.

The verified source remains 0BSD with its SPDX notice intact; this Proof Atlas repository retains its existing Apache-2.0 LICENSE. The original WaveLib LICENSE and development branch are unchanged. Before submitting, the responsible author should review metadata and state scope. The GitHub workflow only calls Palomar's official mechanical preflight and does not create a registry entry.
