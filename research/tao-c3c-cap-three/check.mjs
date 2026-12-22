// Node.js, no dependencies. Integer elimination uses BigInt throughout.
const points = Array.from({length:9}, (_,i) => [Math.floor(i/3),i%3]);
function form(i,r) {
  const [x,y]=points[i];
  return [BigInt(x>=1),BigInt(x>=2),r*BigInt(y>=1),r*BigInt(y>=2)];
}
const diff=(i,j,r)=>form(i,r).map((a,k)=>a-form(j,r)[k]);
const abs=x=>x<0n?-x:x;
function gcd(a,b){return b===0n?abs(a):gcd(b,a%b);}
function normalize(a) {
  const g=a.reduce(gcd,0n);
  return g===0n?a:a.map(x=>x/(a.find(x=>x!==0n)<0n?-g:g));
}
function reduce(a,B) {
  for (const b of B) {
    const i=b.findIndex(x=>x!==0n);
    if(a[i]!==0n) a=normalize(a.map((x,j)=>x*b[i]-b[j]*a[i]));
  }
  return a;
}
const H=new Map();
for(let i=0;i<9;i++) for(let j=i+1;j<9;j++) for(const r of [1n,2n]) {
  const a=normalize(diff(i,j,r));
  if(a.some(x=>x>0n)&&a.some(x=>x<0n)) H.set(a.join(),a);
}
const normals=[...H.values()];
const sixes=Array.from({length:512},(_,m)=>points.map((_,i)=>i)
  .filter(i=>m&(1<<i))).filter(s=>s.length===6);
function verify(rows) {
  const classes=[1n,2n,-1n].map(r=>points.map((_,i)=>points.findIndex(
    (_,j)=>reduce(diff(i,j,r),rows).every(x=>x===0n))));
  for(const s of sixes) if(classes.every((a,i)=>{
    const n=new Set(s.map(j=>a[j])).size;
    return i<2?n<=3:n===6;
  })) throw new Error('Surviving six-edge chart: '+s);
}
let checked=0;
function walk(rows,start) {
  verify(rows);
  checked++;
  if(rows.length===3)return;
  for(let i=start;i<normals.length;i++) {
    const a=reduce(normals[i],rows);
    if(a.some(x=>x!==0n)) walk([...rows,a],i+1);
  }
}
walk([],0);
if(normals.length!==18||checked!==978||sixes.length!==84) throw new Error('Unexpected chart counts');
const witness=[[0,1],[0,2],[1,1],[2,0],[2,1]];
const [x,y,s,t,d]=[([a])=>a,([,b])=>b,([a,b])=>a+b,([a,b])=>a+2*b,([a,b])=>a-b]
  .map(f=>new Set(witness.map(f)).size);
if(x!==3||y!==3||s!==3||t!==3||d!==5) throw new Error('Bad witness');
console.log({normals:normals.length,independent_charts:checked,six_edge_masks:sixes.length,maximum:5});
