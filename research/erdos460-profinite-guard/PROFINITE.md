# Erdős #460(iii): a profinite obstruction beyond ordinary centers

**Written theorem; finite guard and shadow mechanisms in Lean.**
This is a counterexample to a proposed strategy, not to Erdős #460.
The prime-residue abstraction forgets the size of the integer representing
a finite congruence system. This loss cannot be repaired merely by excluding
integer centers or demanding unbounded reciprocal mass of exceptional primes.

For each prime p choose a residue rho(p) in [0,p). Call a positive integer a
profile-rough if a mod p != rho(p) for every prime p<=a. For every epsilon>0,
there exists a single compatible prime-residue profile rho such that

    sum_{profile-rough a} 1/a <= 1+epsilon,
    sum_{p : rho(p) != c mod p} 1/p = infinity   for every integer c.

Each profile lifts to a profinite integer, e.g. take its p-adic component
equal to the chosen natural residue. This is not an assertion about a
single finite n, or about the whole sum along any unbounded sequence of n.

## Construction

Use stages j>=1. Every prime not explicitly assigned a nonzero residue
will have residue zero. At stage j let E be the finite set of primes
previously assigned nonzero residues. For any finite set S of primes write

    W(S) = product_{p in S}(1-1/p)^(-1).

By unique factorization this equals the reciprocal mass of the positive
integers all of whose prime factors lie in S. Set delta_j=epsilon*2^(-j-1).

1. Choose a finite collection U of E-smooth numbers whose omitted
   reciprocal mass is <= delta_j/100. Finite existence follows from
   convergence of the finite Euler product.
2. For each u in U choose a distinct prime q_u > u, larger than all
   prior primes, all congruent to 1 mod 3. Assign residue u mod q_u.
   Call this guard set G. Because G has prescribed finite cardinality,
   choose all its primes so large that
   W(E)(W(G)-1) <= delta_j/100.
3. Choose a finite block P of primes larger than all guards, congruent
   to 1 modulo 3*product_{q in G}q. By Dirichlet's theorem in its reciprocal
   prime sum form, the block can be chosen with 1<=sum_{p in P}1/p<=2.
   Assign every p in P residue 1. Since -log(1-1/p)<=2/p,
   W(P)<=exp(4)<100.
4. The new exceptional set is E union G union P, and proceed.

All assigned primes are distinct, all congruent to 1 mod 3. For c≠1 every
prime from every block P except the finitely many dividing c-1 is exceptional
relative to c. The sum of reciprocals over these blocks diverges. For c=1,
all primes 2 mod 3 are exceptional, since their assigned residue is zero;
this reciprocal sum also diverges.

## The two-sided mass cut

Every prime factor of a profile-rough a must be an exceptional prime:
if p|a with rho(p)=0, that prime excludes a. For a>1 let j be the latest
stage of any prime factor. Uniquely factor a=u v w, where u is E-smooth,
v is G-smooth, w is P-smooth and vw>1.

* If v>1 the reciprocal mass of all such integers (rough or not)
  is at most W(E)(W(G)-1)W(P) <= delta_j.
* If v=1 then w>1. Every new block prime is 1 modulo q_u;
  if u in U, a=u w is congruent to u modulo the corresponding
  guard q_u, and q_u<=a. Thus a is not rough. All remaining rough
  integers are in the old-factor tail, with reciprocal mass at most
  (delta_j/100)*W(P) <= delta_j.

The total contribution beyond 1 is <=2 sum_j delta_j=epsilon.
This establishes the written theorem. Dirichlet's reciprocal prime
sum input follows from the classical logarithmic asymptotic for
prime sums in a reduced arithmetic progression; see, e.g.,
[Kedlaya's analytic number theory notes](https://kskedlaya.org/ant/chap-primes-in-ap.html).
The infinite Euler-product estimate, infinite choice of stages and
profinite realization are not yet formalized in this repo.

## Why the book proof needs an integer-size invariant

Finite CRT matching lets ordinary arbitrarily large positive integers agree
with this profile on an arbitrary fixed prefix. Their rough mass in that
prefix is therefore <=1+epsilon. No claim is made about the offsets past
that prefix, where actual integer n supplies information not retained by
rho. A proof of pointwise divergence must exploit the number-theoretic
relationship between n and the extent of the available congruence window.
A compactness argument based solely on compatible arbitrary residues,
even augmented with the condition of infinite reciprocal disagreement
from every fixed integer center, cannot suffice.

## Lean and finite controls

Guard.lean formalizes the exact finite-prefix shadow, nonzero exceptional
prime-factor condition, and the guard-fiber exclusion (any nonempty
new block product), with the old-tail implication. It is core Lean 4.36.0.
The proof uses no unproved assumptions except the explicitly parametrized
prime predicate and finite block data. The analytic theorem above is written,
not an end-to-end verified Lean result. No priority claim.

Run `bash verify.sh` with the pinned Lean and leanchecker on PATH.
