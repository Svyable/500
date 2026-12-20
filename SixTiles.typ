#set page(width: 174mm, height: 243mm, margin: (x: 19mm, y: 19mm), footer: context [
  #set text(size: 8pt, fill: rgb("176865"))
  #smallcaps[Integer tilings] #h(1fr) #counter(page).display("01")
])
#set text(font: "Libertinus Serif", size: 11.4pt, fill: rgb("19283b"))
#set par(leading: .56em, spacing: .84em)
#let sea = rgb("176865")
#let tag(body) = text(font: "DejaVu Sans", size: 8pt, weight: "bold", fill: sea, tracking: .08em, body)
#let head(body) = block(above: 1em, below: .55em, text(size: 15pt, fill: sea, weight: "bold", body))
#tag[COMBINATORICS  /  COMMON COMPLEMENTS]
#v(5pt)
#text(size: 26pt)[Any five, but never all six] \
#text(size: 11pt, style: "italic")[Sven Hardy Benson]
#v(4pt)
A tile $A$ and a complement $C$ tile the integers if every integer has exactly one expression $a+c$ with $a in A$ and $c in C$. Let $H(m)$ be the least $h$ such that a finite family of size-$m$ tiles shares a complement of least period $m(m+1)$ whenever every subfamily of at most $h$ does. Set $H(m)=infinity$ if no finite test suffices.

#block(fill: rgb("edf5f2"), inset: 10pt, width: 100%)[
*Theorem.* Let $m=3990=2 dot 3 dot 5 dot 7 dot 19$ and $P=m(m+1)$. There are six tiles of size $m$ such that any five share a complement of least period $P$, but all six do not. Thus $H(3990) >= 6 > omega(3990) = 5$ for this period requirement.
]
#head[Put the tiles in a rectangle]
Since $m+1=13 dot 307$, the Chinese remainder theorem gives
$ ZZ"/"P ZZ tilde.equiv G := ZZ"/"m ZZ times ZZ"/"13 ZZ times ZZ"/"307 ZZ . $
Take one integer representative per tile point in $G$ and lift a complement by taking every representative. Unique sums in $G$ then give unique sums in $ZZ$ and conversely. Least period $P$ means that only the zero translation preserves the complement in $G$.

Write $e_p(x)$ for $0$ if $p divides x$ and $1$ otherwise. For each row $i in {2,3}$ and column $j in {5,7,19}$ take the graph
$ A_(i j) = { (x,e_i(x),e_j(x)) : x in ZZ"/"m ZZ } . $
Each graph has $m$ points. The graphs are distinct since the first positive zero of each test identifies its prime. They even share the complement $m ZZ$ in the integers. The difficulty is keeping the least period as large as $P$.
#head[Erase one square]
Delete $(a,b)$. For the other five tiles use the same complement
$ C_(a b) = { (f(u,v),u,v) } , quad f(u,v) = m/a e_307(v) + m/b e_13(u), $
where $u,v$ run through the last two factors of $G$. The crossed arguments are the trick. To represent $(t,r,s)$ we must solve
$ t=x+f(u,v), quad r=u+e_i(x), quad s=v+e_j(x). $
#pagebreak()
#tag[THE PROOF  /  WHY THE SIXTH TILE MATTERS]
#v(5pt)
If $i != a$, reducing the first equation modulo $i$ gives $x equiv t$, so the second determines $u$. Now $f$ modulo $j$ depends only on $u$, since $j divides m/a$. This determines $x$ modulo $j$, hence $v$, and finally $x=t-f(u,v)$. Each test agrees with this final $x$. If $j != b$, start with $v$ instead. At least one route is open.

If $(h,k,l)$ preserves this graph, then $f(u+k,v+l)=f(u,v)+h$. Iterating $m+1$ times gives $(m+1)h=0$, so $h=0$ modulo $m$. The only zero of $f$ is $(0,0)$, since both coefficients are positive and $m/a + m/b < m$. Thus $k=l=0$ too.
#head[Tijdeman’s dilation lemma]
Suppose $|A|=m$ and $A+C$ gives unique sums in $G$. The same holds with $A$ replaced by $d A$ for any positive integer $d$ coprime to $m$, even if $d$ shares factors with $P$.

It suffices to prove this for a prime $p$ not dividing $m$. In the group algebra over $bb(F)_p$, write $[S]$ for the sum of basis elements indexed by $S$. Then
$ [A]^p [C]=[A]^(p-1) [G]=m^(p-1)[G]=[G]. $
By Frobenius the left side counts sums $p a+c$ modulo $p$. Every point therefore occurs at least once. There are exactly $|G|$ pairs, so each occurs once.
#head[One row or one column]
Suppose $C$ works for all six. Stretch by $m+1$ to flatten each tile to the first axis. Thus $C$ is a graph $(F(u,v),u,v)$. Take any difference $(x,y,z)$ of two of its points with $x != 0$. For every cell $(i,j)$ we must have
$ (i divides x and y != 0) quad "or" quad (j divides x and z != 0). $
Otherwise stretch by a positive $d$ with residues $(1,y,z)$ in $G$. The tile point indexed by $x$ becomes $(x,y,z)$, while zero stays zero. This gives two representations of the same sum.

If the left test fails in even one row, the right test holds in every column. Hence either $6 divides x$ and $y != 0$, or $665 divides x$ and $z != 0$. Thus any two values of $F$ agree modulo $6$ or modulo $665$. They all agree in one modulus. If two differ modulo $6$, every third value must agree modulo $665$ with at least one of them, hence with both.

If all agree modulo $6$, fixing $u$ forces $x=0$ since $y=0$ and $6 dot 665=m$. Thus $F$ ignores $v$. If all agree modulo $665$, it ignores $u$. Either way a whole coordinate translates $C$ into itself, contradicting least period $P$. #h(1fr) $square$
#v(2pt)
#text(size: 8.4pt, fill: sea)[#link("https://github.com/Svyable/500/blob/5993a8613d7d3b91cd66bd73bd171d2da2c9e768/novel/426-period-spectrum/Grid.lean")[Lean source ↗ Grid.counterexample] · Adapted proof with AI assistance.]
