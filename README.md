# Erdős 457: exact classical coefficient-one prime upper bound

This snapshot formalizes the known result, not a new open conjecture closure.
The mathematical motivation is the least prime missing from a short interval
product. Erdős recorded the general q(n,k) upper bound in 1979, p. 78 equation (10).
The coefficient-one limit is relevant to the stronger open question of whether
a fixed coefficient strictly below one is possible.

The exact FC statement is the sole mathematical result. Comparator also checks the
shared prime nondivisibility utility as an auxiliary theorem, so it compares its
statement rather than incidental proof-body serialization. For every prime p<q,
p divides the interval product; thus primorial(q−1) divides it. At n≥2,
the logarithm of the product is bounded by log n(log n+log 2). The primorial
PNT in native Mathlib gives a global linear lower tariff. For any epsilon>0,
choose A=(1+epsilon/2)/(1+epsilon), so the logarithmic and constant error terms
are absorbed in epsilon(log n)^2/2 eventually. The nonnegative excess
max(0,q/(log n)^2−1) tends to zero, establishing the exact FC little-o form.

Provenance: [independent proof and CI](https://github.com/Svyable/500/actions/runs/52544349759)
and [actual FC comparison](https://github.com/Svyable/500/actions/runs/52550066970).
The donor g/l PNT reconnaissance led to the native theorem already in Mathlib.
No g/l proof code is copied or used. AI-assisted, owner-directed; no priority claim.

This root-only snapshot is isolated for Palomar's module and source-file rules.
The Solution proof bodies are retained from the verified native source, changing
module declarations, namespace, final theorem name, and visibility only.
Challenge and Solution expose identical least-prime q and target types.
No additional open #457/#1181 claim is made.
