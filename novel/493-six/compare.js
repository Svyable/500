// Independently reconstruct every decision node from explicit labelings.
// Compare rooted game DAGs up to child ordering, retaining multiplicities.
function compare(compile,g) {
  const {nodes,root}=compile(g), n=g.length, B=g.map((_,i)=>1<<i);
  const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
  const pool=perm(B).map(p=>g.map(x=>p.reduce((s,v,i)=>x&B[i]?s|v:s,0)).sort((a,b)=>a-b));
  const memo=new Map(),F=[1,1,2,6,24,120,720,5040];
  const ids=new Map(nodes.map(({op,data},i)=>[op+":"+data.join(","),i]));
  function index(op,a){
    const id=ids.get(op+":"+a.join(","));
    if(id===undefined)throw Error("missing "+op);
    return id;
  }
  const stop=index("stop",[]), size=1<<n;
  function rec(h,k){
    const key=h.join(";");
    if(memo.has(key))return memo.get(key);
    if(!k)return Array(size).fill(stop);
    const obs=new Map();
    for(const a of h)for(let i=0;i<k;i++){
      const x=a[i];
      if(!obs.has(x))obs.set(x,[]);
      obs.get(x).push(a.slice(0,i).concat(a.slice(i+1)));
    }
    const branches=Array.from({length:size},()=>[]);
    for(const [x,child] of obs){
      const s=rec(child,k-1), w=child.length*F[k-1];
      for(let i=0;i<size;i++){
        const moves=[];
        for(let z=x&~i;z;z&=z-1)moves.push(s[i|(z&-z)]);
        branches[i].push(index("act",[w,s[i],...moves.sort((a,b)=>a-b)]));
      }
    }
    const r=branches.map(row=>index("see",row.sort((a,b)=>a-b)));
    memo.set(key,r);
    return r;
  }
  if(rec(pool,n)[0]!==root)throw Error("root mismatch");
  return [memo.size, nodes[root].score];
}
const compile=require("./seven.js");
for (const g of [[1,3,5,10,31,63],[1,3,5,10,23,45,127]]) {
  console.log("Explicit labels, residual pools and root score",g.length,compare(compile,g));
}
