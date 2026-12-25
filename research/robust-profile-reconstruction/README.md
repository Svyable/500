# Robust finite max-profile reconstruction

Finite inverse problems (math.OC, math.NA), inspired by Reale and Astra, [One more copy](https://hexagonmath.org/2612.06669v1), section 9. That work treats exact count-query observations and proves a sharp doubled budget under strict exposure and spanning. This independent development prices tolerance and conditioning explicitly, not a first-priority claim.

Let A be k true profiles, H(q)=max_i <A_i,q> and B at most k competing profiles. All probes q are nonnegative integer count vectors. A measurement fits to tolerance ε when max_j <B_j,q> lies within ε of H(q). For each true profile choose a strict anchor u_i with margin γ>4ε over all other profiles, and active probes v_id that span the coordinates. Observe u_i, v_id, u_i+v_id and u_i+u_j for distinct i,j. If u and v cost at most R, every observation costs at most 2R.

**Quantitative doubling.** There is a bijection f of the two entire lists satisfying |<B_{f(i)},v_id>−H(v_id)|≤2ε. With left-inverse coefficients R_{ikd} satisfying sum_d R_{ikd} v_id(l)=δ_{kl} and sum_d |R_{ikd}|≤κ, we obtain |B_{f(i)}(k)−A_i(k)|≤2εκ for every coordinate. This is a deterministic bound for adversarial panel discrepancies. If both true and candidate envelopes are within δ of the same noisy readings, use ε=2δ, margin >8δ, coordinate tolerance 4δκ.

Why: choose one near-winner per strict anchor. Cross-sum subadditivity defect forbids sharing at margin >4ε. Cardinal cap then exhausts the competing list. A maximizer at a doubled anchor-plus-active probe is within 2ε of its anchor, hence must be that same matched candidate. Signed inverse rows transport errors without guessing conditioning.

The independent integer controls include a tight 2ε active-probe error, an actual equality γ=4ε failure (no bijection matches the active probes), and a spare-profile counterexample even when ε=0. No claim that 2εκ is always sharp for all coordinate panels. Exact mathematical priority and possible weaker hypotheses remain to be checked.

Frozen Mathlib pin fc4f59e5, Lean 4.36.0. AI-assisted; Sven Hardy Benson directed research. Held candidate until source build, standard axioms and independent replay complete.
