# Common-origin window symmetry: fixed classes pay their labels

The result below is written and independently checked; the separate Lean
workflow is the certification gate. It is not a claim that the remaining
≤6-hit profile problem or the source-only first-failure proof is closed.

## Exact phase and action

For a natural window starting at real x≥1, let k=floor x and t be 0 when
x=k and 1 otherwise. Its integer marks are exactly k+j, 0<j<L, where
L=3N+t. Every selected label d uses the same condition d | k+j.

For any positive common period P (in particular lcm of all selected steps),
translation k↦k+P keeps every relative mark and every row. Reflection is
(k,j)↦(−k−L,L−j), followed by a common-period translation if needed to
restore a positive start. The reflected absolute mark is −(k+j), so
divisibility is unchanged. On canonical start residues the involution is

    ρ(k)=(-L-k) mod P.

The fractional phase t=1 is essential. Reflection swaps the outer bands
exactly when t=1. If t=0 it sends y≤N to y'≥2N and N<y≤2N to
N≤y'<2N: the two internal boundary points must be charged separately.

## New fixed-class payment

A reflection-fixed canonical residue satisfies P | 2k+L. Thus for every
selected positive d≤N write 2k+L=dq. If q is even, pay d using

    y=d(q/2+1)-k,   2y-L=2d.

If q is odd, pay d using

    y=d floor(q/2)-k,   2y-L=-d.

In either case k+y is divisible by d, and 0<y<L follows from d≤N and
L≥3N. Within each parity type, the signed doubled distance distinguishes
the labels. Across types the signs differ. This is an injective map from
the selected steps into the actual relative mark pool, so **no
reflection-fixed residue can be deficient**.

Hence the reflection quotient of deficient starts is free: its cardinal
is exactly twice the number of k with k<ρ(k). This reduction holds
independently of the number of rows or their hit profiles. It is stronger
than saying a particular band configuration happens to be symmetric.

There is no extra factor of two available from a physical one-dimensional
glide: absolute reflection reverses the common translation, so (TR)^2=id.
On the separate doubled period cover (period index z, canonical residue k),
the parallel lift G(z,k)=(z+1,ρ(k)) does square to (z+2,k). Reducing z
modulo 2 gives a free involution by parity, but merely recovers the
original period census and is not another independent halving.

## Independent exact finite controls

All nonempty step sets S⊆[1,N] through N=12 and both phase types:
16,356 fixed classes, 90,114 paid labels, including 9,964 odd-quotient
payments, no out-of-window marks or collision. All residue starts through
N=7 were independently checked (26,338 starts) for exact reflected pool
equality. The small range has no deficient starts, so it is not the only
control.

A nonvacuous checked control is Svyable/erdos-650 PR #45, the certified
17-label CRT gadget at pin f1e9dfc. It has 16 marks and each row has
three. The BigInt reflection check below reproduces those counts for
both canonical start residues, which are distinct. Credit the original
gadget and its CRT transport; this lane adds only the symmetry ledger.

```js
const E=[[0,3],[3,0],[0,7],[0,10],[4,3],[3,7],[7,0],[3,10],
 [7,3],[4,10],[10,0],[7,7],[10,3],[7,10],[10,7],[14,0],[14,3]]
 .map(a=>a.map(BigInt));
let Q=1n; for(let i=1n;i<=63n;i++) Q*=i;
const M=190n*Q+1n,N=M+63n*Q,L=3n*N;
const S=E.map(([w,v])=>M+Q*(2n*w+v));
const mod=(a,p)=>(a%p+p)%p;
function inv(a,p) {
 let x=1n,y=0n,b=p;
 while(b){const q=a/b; [a,b]=[b,a%b]; [x,y]=[y,x-q*y];}
 if(a!==1n)throw Error("non-coprime"); return mod(x,p);
}
let X=0n,P=1n;
for(let i=0;i<S.length;i++){
 const d=S[i]; X+=P*mod((2n*Q*E[i][0]-X)*inv(mod(P,d),d),d); P*=d;
}
X+=P*(M+1n);
const k=mod(X-M,P),r=mod(-L-k,P);
function relative(j){
 const z=new Set;
 for(const d of S){
  const lo=j/d+1n,hi=(j+L-1n)/d;
  if(hi-lo!==2n)throw Error("row");
  for(let a=lo;a<=hi;a++)z.add((a*d-j).toString());
 }
 return z;
}
const A=relative(k),B=relative(r);
if(A.size!==16||B.size!==16||k===r||
 [...A].some(y=>!B.has((L-BigInt(y)).toString())))throw Error("reflection");
console.log(A.size,B.size,k!==r); // 16 16 true
```
