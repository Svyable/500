# Stack: reflection-core packing (Erdős 840/864)

This work imports the previously certified repeated-sum chain directly; it does not copy external proof code. Scope: complete finite free variant, not a resolution of the parent conjectures. Priority of the elementary argument has not been established. AI-assisted.

For a finite integer set A and integer s write C_s={x in A:s-x in A}. A repeated sum has two distinct sorted pair representations (diagonals allowed).

**Theorem 1.** For s<t, every pair of different x,y in C_s intersect C_t produces a repeated sum s+t-x-y. In particular r>=2 points of intersection force at least 2r-3 distinct repeated sums. The previous popular-shift theorem applies to s-x with common positive shift t-s; the reversed enumeration is strictly increasing. The interval [0,m], centers m and m+1, attains the bound for m>=3.

**Theorem 2.** If every repeated sum lies in {s,t}, then any two different common-core points satisfy x+y=s or x+y=t. Three distinct common points would give three distinct pair sums, impossible. Consequently |C_s intersect C_t|<=2. Inclusion-exclusion gives the sharp packing bound |C_s|+|C_t|<=|A|+2. Equality is attained by A={0,1,2,4}, with exactly the repeated sums 2 and 4 and two cores each of size 3.

**Additional consequence.** If no repeated sum lies strictly between s and t, no two different common-core points have a sum strictly between s and t. This is a local restriction on consecutive repeated-sum fibers without a global two-center assumption.

The formal statements use the actual repeated-sum predicate from the donor (PR #7, certified at 7ece562c3b0b755157ba6505c0141461fc09f5b8), exact finite injection and duplicate-free list counts. The geometric bridge preserves the underlying set and has no extra mathematical premise. All sources are Lean core (v4.36.0). Run bash check.sh, which also invokes the reflection-specific kernel audit. No certification is claimed until exact-head CI succeeds.

Next wall: quantitative packing for many centers, including overlap multiplicity and nonconcentration at scale. No new asymptotic constant is asserted.
