// Independent finite regression; not a Lean proof or asymptotic experiment.
const primes = [5,7,11,13,17,19,23,29,31];
let cases=0,pairs=0;
for(let mask=1;mask<2**primes.length;mask++){
  const P=primes.filter((_,i)=>mask>>i&1),M=Math.max(...P);
  for(let a=0;a<120;a++)for(let r=3;r<=5;r++){
    const k=r*M,S=Array.from({length:k},(_,i)=>a+i+1).filter(x=>P.some(p=>x%p===0));
    const c=[0,1,2].map(i=>S.filter(x=>x%3===i).length);
    if(9*P.length>S.length**2 || c[0]*c[1]<P.length ||
      c[0]*c[2]<P.length || c[1]*c[2]<P.length) throw Error('capacity');
    for(const [i,j] of [[0,1],[0,2],[1,2]]){
      const seen=new Set();
      for(const p of P){
        const z=a+p-a%p,t=[z,z+p,z+2*p],x=t.find(v=>v%3===i),y=t.find(v=>v%3===j);
        const key=x+','+y;
        if(!S.includes(x)||!S.includes(y)||seen.has(key))throw Error('pair');
        seen.add(key); pairs++;
      }
    }
    cases++;
  }
}
if(cases!==183960 || pairs!==2488320) throw Error('coverage count');
console.log({cases,pairs});
