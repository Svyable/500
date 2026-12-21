// Exact for single graphs through n=8. Integers never exceed n(n!)^2.
// C partitions labels by their visible incidence signatures. Reorder a
// cell so its observed portion comes first. For i used labels and split
// size d in a cell of size a, l used labels on the observed side occur
// in bin(i,l)*bin(a-i,d-l) ways. Decisions come AFTER observing the split.
// L lists residual graphs for all compatible hidden row prefixes.
// A prefix admits product(cell size!) compatible column assignments.
const solver = (n)=>{
let B=Array.from({length:n},(_,i)=>1<<i),N=1<<n,F=[1],pop=Array.from({length:N},(_,x)=>B.filter(b=>b&x).length);
for(let i=1;i<=n;i++)F.push(F[i-1]*i);
let T=new Map();
function trans(C,x){
 let key=C.reduce((s,c)=>s|(c&-c),0)*N+x;if(T.has(key))return T.get(key);
 let D=C.flatMap(c=>[c&x,c&~x]).filter(Boolean),mass=D.reduce((s,c)=>s*F[pop[c]],1);
 function canon(u,C){let s=0;for(let c of C){let t=c;for(let y=c&u;y;y&=y-1){s|=t&-t;t&=t-1}}return s}
 let steps=[];
 function each(j,u,m){if(j==C.length){let choices=[];for(let c of D)if(c&x&~u){let y=c&~u;choices.push(u|(y&-y))}steps.push([canon(u,C),u,m,choices]);return}
 let c=C[j],a=B.filter(b=>b&c),d=pop[c&x];function bin(n,r){return r<0||r>n?0:F[n]/(F[r]*F[n-r])}
 for(let i=0;i<=a.length;i++)for(let l=0;l<=Math.min(i,d);l++){let mult=bin(i,l)*bin(a.length-i,d-l);if(mult){let mask=a.slice(0,l).concat(a.slice(d,d+i-l)).reduce((s,b)=>s|b,0);each(j+1,u|mask,m*mult)}}}
 each(0,0,1);let r={D,mass,steps};T.set(key,r);return r}
let S=new Map;
function split(C,x){let key=C.reduce((s,c)=>s|(c&-c),0)*N+x;if(S.has(key))return S.get(key);
let p=C.flatMap(c=>B.filter(b=>b&c&x).concat(B.filter(b=>b&c&~x))),f=y=>{let z=0;for(let i=0;i<n;i++)if(y&p[i])z|=1<<i;return z};
let arr=Array.from({length:N},(_,i)=>f(i));S.set(key,arr);return arr}
return gs=>{
let memo=new Map(),zero=new Float64Array(N);
function rec(L,C,k){if(!k)return zero;
let key=C.reduce((s,c)=>s|(c&-c),0)+":"+L.join(';');if(memo.has(key))return memo.get(key);
let R=new Float64Array(N),M=new Map();
for(let g of L)for(let i=0;i<k;i++){let p=split(C,g[i]),x=p[g[i]],h=[];for(let j=0;j<k;j++)if(i!=j)h.push(p[g[j]]);h.sort((a,b)=>a-b);if(!M.has(x))M.set(x,[]);M.get(x).push(h)}
for(let [x,h] of M){let {D,mass,steps}=trans(C,x),v=rec(h,D,k-1),W=h.length*mass*F[k-1];
for(let [to,u,m,ch] of steps){let best=v[u];for(let b of ch)best=Math.max(best,W+v[b]);R[to]+=m*best}}
memo.set(key,R);return R}
let z=rec(gs,[N-1],n)[0],d=n*F[n]**2*gs.length;return [z,d,z/d]}};
const cases = [
  [[1,3,5,10,31,63],2536938],
  [[1,3,5,10,23,45,127],144553751],
  [[1,3,5,10,22,41,127,255],10583247000]
];
for (const [g,expect] of cases) {
  if (!g.every((x,i)=>x&(1<<i))) throw Error("diagonal");
  const r = solver(g.length)([g]);
  console.log(g,r);
  if (r[0]!==expect) throw Error("score");
}
if(process.argv.includes("--sweep")){
  for(const n of [7,8]){
    const solve=solver(n);
    let best=1;
    function test(g){
      const r=solve([g]);
      if(r[2]<best){best=r[2]; console.log(g,r)}
    }
    if(n===7){
      for(let i=16;i<32;i++) for(let j=32;j<64;j++) test([1,3,5,10,i,j,127]);
    }else{
      for(const [i,j] of [[23,45],[22,41],[21,42],[21,63]])
        for(let k=64;k<128;k++) test([1,3,5,10,i,j,k,255]);
    }
  }
}
