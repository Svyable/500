# Rank-coverage certificate for the nine-pile integer game
Untrusted C++ selects one of 1684 weighted rank packets for each long permutation and its reversal. Python reconstructs the 504 prefix shards (7!=5040 or 6!=720 depending on prefix length; here prefixes have length three, so 720 per shard). The Lean checker verifies every row, not the C++ or Python solver's correctness. Stable sorting, reversal, and the 4+3+2 grid pincer are separately formalized. All rank-only obligations imply B>=19, but not B=8 yet. The weak-gap certificate numeric tests are independent; a weak coverage proof and the small integer residual remain.

Reproduce from this directory: 
```
g++ -O3 -std=c++17 assign_rank_from_templates.cpp -o assign_rank
./assign_rank
python3 gen_rank_groups.py ..
python3 gen_numeric.py ..
```
The generated Lean module groups are published by exact-head CI. The source-level aggregator `NineRankComplete.lean` matches the generated one byte-for-byte. No proof is assumed if any shard rejects.
