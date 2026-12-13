# Exact hidden memory for a finite progress experiment

Lean 4.36.0, Init only. See Joint.lean and Contrast.lean, namespace Distinction.Joint. Run bash check.sh here. These results concern deterministic state machines. They make no physical identification between state counts and horizon entropy.

## Experiment

Fix k positive and N transitions. Each seed a in Fin k follows the same deterministic update on pairs (visible symbol, hidden state). At each time i from 0 through N all runs display the prescribed symbol v(i). One natural-valued score on the full state increases strictly on each transition during the experiment. The k final full states are distinct, so the seed can be decoded then. Earlier readability is not assumed. The hidden inventory is a finite list covering all possible hidden states.

Test either extra condition separately.

* Transport. For every pair of seeds there is a state map commuting with the update, taking the first seed to the second and mapping the seed family into itself. There is no requirement of invertibility or score invariance. Ordinary transitive symmetries suffice.
* Stopping. Each branch is fixed at time N. There is no requirement of symmetry.

For symbol z write m(z) for its number of visits in the N+1 displayed positions. The exact hidden inventory size under either condition, or both, is

    k × max_z m(z).

Theorem budget_both states the equivalent budget test for every z. The optional Boolean in Fits selects stopping when true and transport otherwise. Theorem synchrony_equivalence equates feasibility at the same budget. It does not say every transporting machine stops or every stopped machine has a global symmetry.

## The obstruction

Suppose branch a at i met branch b at j with i < j. Pick a commuting map sending a to b and inducing f on seeds. Repeated application yields equality between branch f^n(a) at i and branch f^(n+1)(a) at j. Strict progress on that latter branch makes the scores at time i along f^n(a) strictly decrease forever. A finite seed set forbids this. This uses no comparison of scores under the map.

Alternatively, with stopping, advance the collision N−j times. Branch a reaches a fixed state before its last required increase. Both arguments exclude unequal times. A same-time collision propagates to the terminal states, so the seeds agree too. Restrict the resulting injection to one visible symbol. All k times m(z) pairs need different hidden states.

## Construction

Store the seed and the zero-based occurrence number of the current symbol. The symbol and occurrence number recover the time. Decode, advance one step, clamp at N, and re-encode. The same update works for all seeds and commutes with every relabeling. It stops at N. The decoder in timestamp uses classical choice for existence. The accounting charges runtime hidden states, with the prescribed finite schedule compiled into the transition rule. It does not charge the rule description or assume a random source generates the seed. The theorem measures the cost of retaining an externally supplied distinction, not creating one from an invariant start.

## Sharp controls

| Visible record | Hidden states needed |
|---|---:|
| Constant through N | k(N+1) |
| Time itself | k |
| 0,1,0,1,0,1 with two seeds | 6 |

Drop both extra conditions and take a constant display. The exact full state budget falls to N+k. Take the final state with smallest score. Its N predecessors have scores below every final score and are mutually distinct. For equality use a chain of length N+k with starts at positions 0 through k−1 and saturating successor. The terminal states are distinct but earlier branches can meet later ones at different times. Theorem strict_separation proves the gap for all k>1 and N>0. The singleton visible coordinate is suppressed in PlainFits.

This is a finite-horizon result. The clock example spends visible states freely. For a constant display, any fixed finite hidden capacity eventually fails as N grows. No novelty or Comparator claim.
