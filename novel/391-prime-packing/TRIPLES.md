# Sharp universal tolerance for every three-point shape

Use [the universal test definitions](CUTOFF.md). Translate the least point to zero and write the offsets as $H=\{0,a,a+b\}$ with $a,b>0$. Divide both gaps by their gcd to get $u,v$. Set

$$
m=\begin{cases}
u+2v & 2u+v\equiv 1\pmod 3,\\
2u+v & \text{otherwise},
\end{cases}
\qquad c=\lceil m/3\rceil .
$$

For positive integers $p,q$ and any permitted exponent schedule $e$, [Triples.sharp](TripleGeneral.lean) proves

$$
(\exists d>0,\ \mathrm{Achievable}(dH,p,q,e))\iff mp<cq.
$$

The test is fixed before the target set. The dilation is fixed before the target and the test sizes. Equality fails for **every** dilation, even though the input hypothesis already requires strictly fewer than $pk/q$ misses. Below the threshold, **multiples** gives a single $D>0$ depending only on the gaps and tolerance. Every positive multiple of $D$ works for every permitted schedule. The test itself may vary with the multiple and schedule. Sufficiency for an arbitrary prescribed spacing does not follow.

| Gaps | Reduced gaps | m | Cutoff |
|---|---|---:|---:|
| 1, 1 | 1, 1 | 3 | 1/3 |
| 1, 2 or 2, 1 | 1, 2 or 2, 1 | 5 | 2/5 |
| 6, 15 | 2, 5 | 9 | 1/3 |
| 1, 5 | 1, 5 | 11 | 4/11 |

## Proof and finite bounds

[finite_sharp](TripleGeneral.lean) first characterizes when some finite set requires more than a $p/q$ fraction of deletions to destroy all translates. Removing a common factor uses residue strips in one direction and scaling in the other. Reflection reverses the two gaps. Call the oriented primitive gaps $r,s$, with $L=r+s$ and $m=L+r$.

* For the obstruction, move around the residues modulo $m$ in steps of $r$. Coprimality makes this a complete cycle. The offsets $L,0,r$ are consecutive in that order. Give point $x$ the colors $x+3jr$ modulo $m$ for $0\le j<c$. Each translate sees every color. Averaging the deletion of one color over all colors costs at most $c/m$ on any finite set.
* For sufficiency, [TripleWindows](TripleWindows.lean) counts marks on the complement of a translate-free set. For $X_t$ marks in the length-$m$ window starting at $t$, a local double count gives $m\le 2X_t+X_{t+L}$. Since $3c\le m+1$, the clipped surplus $D_t=\min(c,\max(0,X_t-c))$ satisfies $c+D_t\le X_t+D_{t+L}$. Summing gives $nc\le mM+Lc$ for $M$ marks in $[0,n+m)$. Thus any $n>pm^2+qLc$ suffices in the oriented primitive case when $mp<cq$.
* Transport this finite witness back to the original gaps. If its size is $w$, take $D=w!$. Scaling by a positive multiple of $D$ makes the witness admissible. [Amplification](Transfer.lean) supplies the universal test.

## Priority and scope

Frankl, Kupavskii and Sagdeev, [Solution to a conjecture of Schmidt and Tuller on one-dimensional packings and coverings](https://arxiv.org/abs/2203.03873) (2022), Theorem 1, already give the exact covering density. Their two-ceiling formula simplifies to the orientation above. The periodic construction and local count follow §2, Propositions 2–4, including the Schmidt–Tuller construction credited there. The Lean development uses finite inequalities throughout.

The contribution here is the formal finite proof with an explicit end correction and the transfer to the repository's universal tests, including uniformity over multiples and schedules. Searches of indexed Lean files for Schmidt with Tuller, Kupavskii with Sagdeev, and the paper identifier found no match. That search misses unindexed branches and differently named developments. No first-formalization or research priority claim is made. The result concerns arbitrary target sets and supplies no prime tuple conjecture or prime shift.
