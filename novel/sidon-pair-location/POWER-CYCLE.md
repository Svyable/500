# Arbitrarily long genuine Sidon cycles

Stacked on certified PR #94 head defc9fec6dc473fb85d51749cd6e0bd9ada8dcf1.

For every k >= 2, let x=2^k and A={x-2^i:0<=i<=k} union {2x-1}.
The complete strong Sidon insertion theorem targets:
- A is strong Sidon and x is not in A.
- Its normalized mixed certificates are precisely k+1 listed vertices.
  Head x-2^0 has tails 0 and 2x-1. Head x-2^(i+1) has diagonal
  tails x-2^i. Their consecutive head-tail edges close up.
- No midpoint obstruction occurs.
- Inserting x after deleting old labels at budget b is possible iff
  floor(k/2)+1 <= b. This is ceil((k+1)/2), so arbitrary odd/even
  cycle parity costs actually occur.

Proof: for two equal sums of powers of two with ordered exponents, the
largest exponents agree (a lower largest exponent gives a sum at most
the next power, strictly below the other sum). Subtract to identify the
smaller exponent. The low-low sums of the shifted set are therefore
unique. The high label is above every low-low sum, and high-high is
strictly larger than every high-low sum. Each low head admits its
listed collision; the high head cannot collide. The previously certified
head-ownership theorem excludes all further certificates. All low labels
are either zero or at least two, excluding a midpoint with the high label.
Alternate heads explicitly cover the cycle and the two-role lower bound
is sharp. No search or graph optimizer appears in the universal proof.

The powers-of-two construction was already written in #94, independently
tested for k=2..15. This branch targets its full Lean formalization rather
than claiming the finite tests prove the infinite family. New-head
certification requires exact-head CI. No mathematical priority claim,
main conjecture resolution, or registry action.
