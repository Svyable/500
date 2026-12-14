# Necessary condition for subquadratic second support

For **any** invertible transition B with inverse Y in characteristic p > 2 and n = p+1, write s for the number of nonzero second scores. There is one scalar d, common to every column, such that

    (n−2) · #{ x : B(x,i)Y(i,x) ≠ d } ≤ 12s   for every i.

In particular if any column has no value occurring more than half the time, s ≥ n(n−2)/24. The estimate leaves open columns with a large common atom. Flat transitions are handled separately by Rectangle.

## Counting proof

Use the existing counts W,M and put c = W−2M, d = −c/(4M), F(x,i) = c + 4M B(x,i)Y(i,x). For two distinct slots i,j let E(x) = F(x,i)+F(x,j). By the two-position identity, if x≠y and E(x)+E(y)≠0, a supported permutation realizes x,y at i,j in one of the two orders. Hence at most 2s ordered pairs have this property.

Let t count the nonzero E values with multiplicity. The t(n−t) pairs with first value nonzero and second zero count, as do the reversed pairs. Among the t² nonzero pairs at most t²/2 cancel, since opposite nonzero values form disjoint classes of sizes a,b with 2ab ≤ (a+b)²/2. Removing at most t diagonal pairs gives 2s ≥ 2t(n−t)+t²/2−t ≥ (n−2)t/2.

Fix i and choose two further slots j,k. If F(x,i)≠0 then at least one of the three pair sums on i,j,k is nonzero, since twice F(x,i) is their signed sum. The union bound proves the claim. No assumption on W or on the ratio signs enters this estimate.
