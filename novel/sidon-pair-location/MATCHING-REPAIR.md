# Exact Sidon insertion via matching

Unconditional free variant, stacked directly on the certified two-role bound in InsertionRepair.lean (previous PR #8, head 38388d657d8266cf936099aa9a0b69dd3954229e). No external code copied; no priority claim.

Let A be a finite Sidon set, x outside A, and L the exact list of normalized mixed triples x+a=b+c. Graph vertices are certificates in L, with adjacency when they share an old element. Let nu(L) be maximum matching size. Every old element hits at most two distinct certificates, by the previous theorem. The mixed deletion optimum is exactly |L|-nu(L).

For full insertion, a midpoint constraint 2x=b+c is also possible. There is at most one such unordered pair. If none, the same formula is exact for full repair. Otherwise, write L_v for certificates not containing v. The full optimum is exactly 1+min(|L_b|-nu(L_b), |L_c|-nu(L_c)). No graph optimization oracle is used: Pairing L m is a permutation of the list into singles and m adjacent-pair blocks, precisely a matching for duplicate-free L. The budget equivalences quantify over all such witnesses and all natural budgets, so establish the optimum formula without a separate maximum-existence API.

Proof both directions: a deletion cover assigns each certificate to its first deleted element; each group has at most two certificates by cover_bound. Groups of size two give disjoint matching edges; unmatched certificates are singles. Conversely a matching selects one common old vertex per pair and one head per single, obtaining a cover of cost |L|-m. The full Sidon criterion classifies a violating pair-sum equation by occurrences of x; if both sides contain x, cancellation forces equality of the unordered pairs. If only one side contains x, it is either mixed or midpoint. The midpoint branch pays for an endpoint and applies the mixed theorem to the residual graph. Deletion witnesses are lists, so repetitions and irrelevant elements are allowed, but removing them cannot increase the cost. Conversely all selected vertices for the matching come from old certificates, and midpoint endpoints are old vertices.

Exact negative control: A={0,2}, x=1 has zero mixed collisions yet needs one deletion. The standalone checker exhausts every Sidon subset of [0,10], all outside candidates in that interval, every deletion subset, and independently computes maximum matchings.

Primary theorem declarations: cover_budget_iff, mixed_budget_iff, insertion_iff_covers, no_midpoint_budget_iff, midpoint_budget_iff. Parent Erdős #156/#340 remain open or independently assessed; no main problem resolution claimed. No Palomar submission. Research proof AI-assisted. 

## Two distinct holes

For distinct natural labels x,y outside A, any single-insertion deletion lists
D,E can be combined at cost at most |D| + |E| + 2 (TwoHole.lean, two_hole).
Taking optimal lists gives the same inequality for minimum costs.

After both lists are removed, every obstruction uses both holes. There is at
most one unordered old pair summing to x+y and at most one oriented old pair
with x+c=y+e. If that difference pair exists, an old a with 2x=y+a
would give x+e=a+c, contradicting feasibility of x. The reverse argument
excludes 2y=x+b. Delete one endpoint per pair. Without a difference pair,
pay for the special points a,b first. If both exist they already form the
unique sum pair. Otherwise one deletion remains for that pair.

For A={0,3}, each of 1 and 2 goes in free. Keeping 0 gives 1+1=0+2,
and keeping 3 gives 2+2=1+3. TwoHoleControl.lean refutes the universal
bound with extra cost one.
