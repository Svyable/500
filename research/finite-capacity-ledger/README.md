# Finite capacity ledger

A pure finite arithmetic abstraction of the physical capacity invariant in
[Svyable/space-economy](https://github.com/Svyable/space-economy/tree/57a3d3149b4b32f5146bc1f8d9ffd6a07592c012),
especially `docs/CAPACITY_RIGHTS.md` and `docs/RESERVATION_EXPIRY.md`.
No product source is copied or altered. The model does not establish
the JavaScript implementation's correctness or a production system.

Actual guarded integer moves conserve available + held + used.
A reserve consumes available inventory and creates a hold. A release
returns an existing hold to public capacity; a fulfillment consumes that
hold into used capacity, not availability. Internal hold reassignment
has no physical movement and can be omitted.

For each ordered prefix, let L be reserve minus release and H be release
plus fulfill minus reserve. The exact sequential feasibility criterion
is max(prefix L) <= initial available AND max(prefix H) <= initial held.
Both maxima include the empty prefix, are attained, and compose exactly
under concatenation: peak(x ++ y) = max(peak(x), total(x)+peak(y)).
For zero initial held, no amount of public capacity repairs a positive
H peak; when H peak is zero, L peak is the attained sharp minimum initial
capacity. This is not an approximate aggregate demand bound.

Authenticated request keys are already trusted inputs to the mathematical
model, not a claim of authentication. The canonicalizer remembers the
first payload per key, erases exact retries, and rejects conflicting
payloads. The acceptance criterion is the existence of this canonical
trace with both prefix constraints satisfied. Distinct actors can reuse
the same request identifier independently, when the key includes actor.

This is aggregate capacity arithmetic **after** validating lifecycle and
authorization separately (including expiry eligibility, per-order holds,
versioning, funded status and all ownership rules). It does not prove
those validations or allow automatic expiry, actual payments, market
operations or orbital control.

Exact controls:
* Reserve, release, reserve versus reserve, reserve, release (unit amounts)
  have the same terminal totals but require capacities one and two.
* Fulfill is not release; a subsequent reserve may need another unit.
* A release before a hold cannot be repaired by larger capacity.
* Same-key same-payload retry is not a second charge; differing actor
  keys are independent; conflicting payload is rejected.

Independent exact integer enumeration over all six positive-size move
types (amounts one and two), traces of length up to six and starting
available/held balances 0..3: 55,987 traces, 895,792 initial-state tests,
52,847 accepted traces, 761,426 prefix-concatenation checks. All exact
feasibility, conservation, signed terminal balance, minimum and composition
checks passed. The Lean theorems themselves are uniform, not empirical.

AI-assisted proof development. Classical finite prefix accounting; no
historical priority claim.
