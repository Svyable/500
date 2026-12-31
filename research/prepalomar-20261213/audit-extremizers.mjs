// Exact integer propagation. Validity of certificate rows is supplied by the
// previously kernel-checked E13/E14 proofs; this script checks dual coverage,
// slack and propagation only. Run from a clone containing the pinned commits.
import {execFileSync} from "node:child_process";
const cases=[[13,"4b3f20c2457cd1696d9291aaf518701586cdee27",7936],[14,"48e0cb200787418207e1aae2b8a356bef8c7b42f",15992]];
function audit(n,j,M){
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const pc=m=>m.toString(2).replace(/0/g,"").length;
  const small=Array.from({length:1<<n},(_,m)=>m).filter(m=>pc(m)<=4);
  const D=j.D,S=M-((1<<n)-small.length),gap=j.rhs_total-D*S;
  check(Number.isSafeInteger(D)&&D>0&&gap>=0&&gap<D,"dual scale/slack");
  const coef=new Map(small.map(m=>[m,0])),rules=[];
  let rhs=0;
  for(const r of j.rows){
    check(["mono_shift","pair","triple","quad","upper"].includes(r.kind),"row kind");
    check(Number.isSafeInteger(r.weight)&&r.weight>0,"row weight");
    const a=r.masks.map((m,i)=>[m,r.kind==="mono_shift"&&i===1?-1:1]);
    check(new Set(r.masks).size===r.masks.length,"distinct row masks");
    for(const [m,k] of a){check(coef.has(m),"mask in inventory");coef.set(m,coef.get(m)+k*r.weight)}
    rhs+=r.rhs*r.weight;
    if(r.weight>gap)rules.push({a,b:r.rhs,eq:true});
  }
  check(rhs===j.rhs_total,"dual RHS");
  check([...coef.values()].every(c=>Number.isSafeInteger(c)&&c>=D),"dual coverage");
  const known=new Map([...coef].filter(([m,c])=>c>D+gap).map(([m])=>[m,0]));
  const set=(m,v)=>{check(!known.has(m)||known.get(m)===v,"conflicting value");known.set(m,v)};
  const initial=known.size;
  for(const m of small)for(let i=0;i<n;i++)if(m>>i&1)
    for(let k=0;k<i;k++)if(!(m>>k&1))rules.push({a:[[m,1],[m^(1<<i)^(1<<k),-1]],b:0,eq:false});
  rules.push({a:small.map(m=>[m,1]),b:S,eq:true});
  let rounds=0;
  for(;;){
    const prev=known.size;rounds++;
    for(const {a,b,eq} of rules){
      let lo=0,hi=0;const unk=[];
      for(const [m,k] of a){
        if(known.has(m)){lo+=known.get(m)*k;hi+=known.get(m)*k}
        else{lo+=Math.min(0,k);hi+=Math.max(0,k);unk.push([m,k])}
      }
      check(lo<=b&&(!eq||hi>=b),"infeasible propagated row");
      for(const [m,k] of unk){if(lo===b)set(m,k>0?0:1);if(eq&&hi===b)set(m,k>0?1:0)}
    }
    if(known.size===prev)break;
  }
  const special=(1<<(15-n))-1;
  check(known.size===small.length,"unforced mask");
  check(small.every(m=>known.get(m)===Number(pc(m)+pc(m&special)>=4)),"weighted family mismatch");
  return {n,small:S,gap,total:small.length,initial,forced:known.size,ones:[...known.values()].filter(x=>x===1).length,rounds};
}
for(const [n,sha,M] of cases){
 const path=`novel/e${n}-4-kleitman/cert.json`;
 const j=JSON.parse(execFileSync("git",["show",sha+":"+path],{encoding:"utf8"}));
 console.log(JSON.stringify(audit(n,j,M)));
}
