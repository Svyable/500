# Tight signed-line tariff and cubic upper constant

This is an isolated continuation of the actual weak monotone integer square-pile threshold result (not the original real-valued Erdős #1026). Earlier lower proof is unchanged at 643094bd72725fbf65cad9815aff0bb7bf36fed3.

Let n be the count of tiles met by one line, g its uncovered length, V the sum of absolute deviations from base B, v their squared sum, and F the signed field sum on that line. With board side S=kB+A, the exact identity is F−BA=−Bg−B²(n−k)+v. If n=k it is the old exact formula. Otherwise the integer cardinality difference implies B≤A+g+V. Assuming 16A≤B and B/2≤w_i≤2B, one has V²≤4kv and |F|≤2BV. Split at V=B/2: large V pays |F−BA|≤5V², small V forces 16g≥7B and |F−BA|≤3Bg. This proves a uniform signed tariff 5(Bg+4kv), replacing 1024(Bg+4kv).

The existing directed comparison proof now yields collective error 80(BH+8kBE). Keeping the earlier half-axis tariff, coarse tolerance U=floor(B/8), and all gap/rank hypotheses intact, use fine tolerance T=1024(k²+floor(E/B)+1). At B≥65536k³, the same absorption proves E≤8Bk² while a long chain requires B²≤8kE, a contradiction. The new upper coefficient is 16,384 times smaller than 2³⁰. The combined endpoint retains the exact constructive lower formula. No global optimality of either tariff or leading threshold coefficient is claimed.

Prior proof/source credit: Svyable/Codex collective slice argument and Tidor–Wang–Yang Corollary 3.5. Independent integer line controls exercise exact identity, both branches, and two dropped-premise mutants. All source modules warning-fatal and independently replayed before theorem label.
