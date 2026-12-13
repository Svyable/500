# Sharp one-point Sidon insertion obstruction

**Target:** a separately named unconditional deletion obstruction related to Erdős #156 and #340, not a solution of either parent problem. The exact result is for all finite lists of natural numbers satisfying the Sidon condition, with candidate x outside the list. No novelty priority claim.

Write M(A,x) for the number of distinct normalized triples (a,b,c) in A^3 with b<=c and x+a=b+c. For a deletion list D, let A\\D be the list filtered to retain vertices not in D. If A is Sidon and inserting x into A\\D yields a Sidon set, then

    M(A,x) <= 2 |D|.

The count is an actual exhaustive list, deduplicated and proved to contain precisely the normalized triples. D may contain repeated or irrelevant vertices; the inequality still holds. For ordinary sets use distinct D. The theorem does not count midpoint collisions 2x=b+c, and does not assert the converse.

**Proof.** For a fixed head a, Sidon sum uniqueness fixes the unordered pair {b,c}. For a fixed tail vertex v, two certificates have x+a=v+b and x+a'=v+b', hence a+b'=a'+b. Sidon gives a=a' and b'=b, or a=b and a'=b'. The latter forces x=v, impossible. So each vertex has at most one head certificate and one tail certificate (count the diagonal tail only once). Any successful deletion must hit every original certificate. Charging at most two certificates to each deleted vertex gives the inequality.

**Sharpness.** A={1,2,4}, x=0, D={2}. The distinct mixed collisions are (2,1,1) and (4,2,2). The final {0,1,4} is Sidon. The count is two and the deletion size is one, so no smaller uniform coefficient can work. The bound also handles empty and duplicate deletion lists. A possible future global bridge is to use collision multiplicities across x to lower-bound deletion budgets for maximal Sidon sets; that stronger statement is not asserted.

The implementation imports the repo's core-only SidonPairLocation module unchanged, with exact hypothesis transport: its IsSidon and sum_owner_unique give the head uniqueness; cross-sum identity and x outside A give tail uniqueness. No external code copied. Research proof is AI-assisted. Compare existing Sidon insertion / maximality literature before asserting novelty.

Run bash check-insertion.sh from this directory. CI explicitly builds the proof with warnings as errors, checks the seven named axioms reports, and runs an independent brute-force checker. A committed source alone is not proof of a successful run.
