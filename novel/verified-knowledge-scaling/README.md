# Verified knowledge accumulation: conditional arithmetic

This small model counts distinct verified facts K(t) on discrete steps. A verification budget V bounds fresh facts per step. A proportional-growth certificate is an assumption, not a claim about actual AI systems.

* If each transition obeys a K(i) ≤ b K(i+1), then a^t K(0) ≤ b^t K(t).
* If each transition obeys K(i+1) ≤ K(i)+V, then K(t) ≤ K(0)+tV. Both certificates on the same horizon imply a^t K(0) ≤ b^t(K(0)+tV).
* The stronger local capacity inequality is (a−b)K(i) ≤ bV when a≥b. For a>b and K(0)>0 every step is a strict integer increment. For h≥1 transitions this gives (a−b)(K(0)+h−1) ≤ bV, ruling out perpetual proportional growth at fixed budget. Neither zero seed nor equal rates suffices; explicit controls exhibit both.
* A worked finite control starts at one fact, seeks doubling and has V=10. Four transitions are attainable, five impossible.
* If per-call fresh cost is p+r and shared preparation costs C plus m recurring calls of cost r, the exact break-even is C≤mp; savings are mp−C when break-even holds.
* For actual finite sets of known and incoming facts, each union increases the cardinality by exactly the number of incoming facts outside the known set. The cumulative ledger identity sums those distinct fresh increments. A duplicate control demonstrates why merely adding batch sizes is unsound.

No claims of mathematical priority or observed model scaling. Certification of each fact and all rate/budget hypotheses belong to the caller. The theorem abstracts the resulting verified ledger only.

## Delayed reusable verification capacity

Let r≥2, k>0, and d≥0 be integer growth factor, initial distinct verified stock, and maturation delay. Suppose K(0)=k, rK(t)≤K(t+1), and K(t+1)−K(t)≤V+β(K(max(t−d,0))−k), where V is baseline fresh capacity and β durable per-step slots per post-seed verified fact. The exact perpetual feasibility condition is

    V ≥ (r−1)r^d k    and    β ≥ (r−1)r^d.

The delayed-stock inequality follows by growth iteration: (r−1)r^d K(s)≤V+β(K(s)−k). At s=0 it gives startup capacity; unbounded positive growth forces the mature-slot threshold. The schedule K(t)=r^t k attains both. Thus delay 3 with doubling requires V≥8k, β≥8; β=7 is impossible for every baseline. Delay zero has tax r−1. Without a positive seed an empty ledger satisfies zero capacity. The delay counts epochs precisely: t=d still sees only the seed, and the first post-seed capacity is available at t=d+1. The caller, not this arithmetic, certifies facts and the durable-slot hypothesis. No empirical scaling or priority claim.
