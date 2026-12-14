# Sharp descent for the residue numerator

[Exact maximum for every multiplier and arbitrarily large witnesses](EXACT.md) supersedes the upper bound below.

For every $t,q\ge2$ suppose $0<A<tq$, $\gcd(A,tq)=1$, and every canonical continued fraction digit of $A/(tq)$ after the initial zero is at most $k$. Then the numerator $A\bmod q$ at denominator $q$ has all digits at most

$$ t(k+2)-2. $$

This saves one over the previous estimate in Transfer.lean. The proof gives the same upper bound on the minimum over numerators in the Formal Conjectures convention. The examples establish optimality for this particular numerator map when $2\le t\le k+1$. They do not give minimax lower bounds. No resolution of unrestricted Atlas 482 or literature priority is claimed.

## Why the extra unit disappears

Put $Q=tq$. Take a reduced Euclidean frame with $q=PV+RU$, $R>0$, signed multiplier $Y=\pm A\bmod q$, $YV=R$, $YU=-P$ modulo $q$. Suppose $D=\lfloor P/R\rfloor\ge t(k+2)-1$. Put $y=tV$, $e=tR$. Since $k\ge1$ and $q\ge DRV$,

$$ 2ey<Q,\qquad (k+2)ey<2Q. $$

Locate the original frame $Q=pv+ru$ with $v\le y<u+\lfloor p/r\rfloor v$ and signed multiplier $X$. Best approximation gives $r\le e$. Negative alignment $Xy=-e$ would force $Q$ to divide $ry+ev$, positive and smaller than $Q$. Positive alignment forces $Q$ to divide $py+eu$, positive and strictly less than $2Q$. Thus $py+eu=Q=pv+ru$, forcing $y=v$. The congruence $ry=ev$ modulo $Q$ is an equality by size, so $e=r$. Also $u<v$ since equality would force $Q\mid p+r$ while $v\ge2$.

The crucial extra information is $u\equiv U\pmod V$. Indeed $X$ reduces to $Y$, so $Pu\equiv pU\pmod q$. Multiply by $V$ and use $q=PV+RU=pV+Ru$ to get $qu\equiv qU\pmod{qV}$. Hence $u+V\le U+tV$. Substituting this and $p<(k+1)tR$ in the two frame identities yields

$$ (P+R)V+RU=q+RV<t(k+2)RV+RU. $$

Consequently $D+1<t(k+2)$, a contradiction.

## An infinite family of equality examples

For $k\ge2$, $2\le t\le k+1$, take $q=t(k+2)-2$ and $A=q+1$. The digits at $tq$ are

* $[1,1,k,2]$ for $t=2$,
* $[t-1,1,k,1,t-1]$ for $t\ge3$.

Their continuants give exactly $(tq,q+1)$. At $q$ the residue is one and the word is $[q]$.

## Replay

Run `bash check.sh` in this directory. The new declarations are Transfer.residue_descent, Transfer.descend_two, Transfer.residue_attained and Publication.descent_two, under ProofAtlas500. The original weaker interfaces are retained.
