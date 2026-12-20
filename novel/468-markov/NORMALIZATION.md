# Atlas 468. Normalize both radii before decoding

This is a paper reduction of the [reverse decoder in PR 246](https://github.com/Svyable/500/pull/246).
It has not been checked in Lean. Assume an integer maximum m ≥ 2 and
use the [Paired criterion in Svyable/500 PR 243](https://github.com/Svyable/500/pull/243).
Write N(x,y) = x² + y² + 3mxy. All four witness entries x,y,z,w and both radii are
positive integers. The radii satisfy AB = m²,
N(x,y) = B² and N(z,w) = A². Alignment gives

    3mp − 2q = Ay + Bz,     3mq − 2p = Bw + Ax,     gcd(p,m) = 1.

Let g = gcd(A,B). Since g² divides m², g divides m. The second equation
gives g dividing 2p, hence g divides 2. For even m and g = 1 one radius
is odd and the other divisible by four. If A is odd then x,y are even by
the displayed equations. Replace

    (A,B,x,y,z,w) ↦ (2A,B/2,x/2,y/2,2z,2w).

If B is odd use the inverse scaling. Both norm identities hold and all
four scaled entries Ax, Ay, Bz, Bw are unchanged. Thus every alignment
condition is unchanged, while the new gcd is two. We may therefore take

    A = d a²,   B = d b²,   m = d ab,   gcd(a,b) = 1,   d = gcd(m,2),

since the two coprime quotients by d multiply to a square.

Both a and b are odd. Otherwise d = 2 and 4 divides m. If a is even
then 8 divides A. Reducing N(z,w) modulo four forces z,w both even.
Divide both by two and apply the same test again, giving 4 | z,w.
The second alignment equation then implies 2 | p, a contradiction. If
b is even use N(x,y) instead.

Every odd prime divisor of ab is 1 modulo four. Indeed, if a prime
congruent to 3 modulo four divides a, then N(z,w) forces z,w both zero
modulo this prime, whence the second equation forces p zero as well.
The argument for b uses N(x,y).

In particular, letting c = min(a,b), e = max(a,b), the smaller norm
gives d² c⁴ ≥ 3m + 2, so 3e < d c³. This implies c > 1, hence c ≥ 5.
A decoder need scan only coprime factor pairs satisfying these conditions.
This is a necessary restriction on a collision. It leaves the general
case of two unequal normalized radii unresolved.
