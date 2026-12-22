# Erdős #278: a local packing test for exact coverage

A written sufficient criterion, not a general solution or a Lean-checked theorem. The signed independence-polynomial formula given a coprime-disjoint choice is Schroeder's [Theorem A](https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf#page=3). We replace its simple optimizer criterion (“at most p users of each prime p”) by a prime-power capacity test; priority for this extension not established.

Let A be a finite set of positive moduli. Assume at every prime p that divides a modulus,
\[
      \sum_{n\in A:\,p\mid n}p^{-v_p(n)}\le 1 .
\]
Then the maximum covered density is
\[
  1-\sum_{\substack{S\subseteq A\\S\ {\rm pairwise\ coprime}}}
        (-1)^{|S|}\prod_{n\in S} n^{-1}.
\]
An attaining vector can be constructed directly, with no optimization over residues.

**Local construction.** A class modulo p^e fixes the first e low-order digits of the p-coordinate. Process the exponent lengths in nondecreasing order. Each previously assigned prefix of length f blocks p^(e−f) length-e choices. These blocked sets are disjoint. The capacity test including the next word gives sum of blocked counts at most p^e−1, leaving a choice. This is the elementary p-ary Kraft argument. The capacity condition is also necessary for all these local cylinders to be disjoint, since their measures add. It need not be necessary to separate all noncoprime pairs globally: a pair sharing several primes may need separation at only one of them.

**Global optimization.** Work in the uniform period modulo lcm(A) and its independent prime-power coordinates. Fix all coordinates but p. If an event not using p is already satisfied, coverage in that fibre is full. Otherwise the eligible events using p are precisely those whose other coordinates match. Their union on the p-coordinate cannot exceed the sum of their cylinder measures. The disjoint local assignment attains that sum for every eligible subset simultaneously, so replacing the p-coordinate cannot decrease coverage. Repeat at every prime; independence and CRT realize all local choices together. Under this choice a subfamily intersects precisely if its moduli are pairwise coprime, and its intersection then has measure equal to the product of reciprocal moduli. Inclusion–exclusion gives the formula.

**Control beyond the prime-count criterion.** For A={4,8,6,9}, prime 2 has three users but their cylinder masses sum to 7/8. Choose residues 0,2,1,0 respectively. The only non-singleton terms in the formula come from the pairs {4,9} and {8,9}, so the maximum is 11/18. Exact enumeration of all 1,728 vectors attains 44 of 72 points, with 144 attaining vectors. Evaluation of the resulting independence polynomial can still be counting-hard; the new criterion only removes search for an optimizing residue vector.
