// Independent finite regression; not a kernel proof.
let count=0,equal=0;
for(let t=1;t<=30;t++)
  for(let a=0;a<=t;a++)
    for(let b=0;b<=t;b++)
      for(let c=0;c<=t;c++){
        let A=t-a,B=t-b,C=t-c;
        let cap=a*b+A*B+a*c+A*C+b*c+B*C;
        if(t*cap!==t*t*t+2*(a*b*c+A*B*C)) throw Error("identity");
        count++;
        if(cap===t*t){
          equal++;
          if(Math.min(a,b,c)!==0||Math.max(a,b,c)!==t) throw Error("purity");
        }
      }
let primes=[5,7,11,13,17,19,23,29,31],blocks=0,sat=0;
for(let mask=1;mask<512;mask++){
  let P=primes.filter((_,i)=>mask>>i&1),M=P.at(-1);
  for(let a=0;a<100;a++) for(let k of [3*M,3*M+1,4*M]){
    let q=[[0,0],[0,0],[0,0]],covered=0;
    for(let x=a+1;x<=a+k;x++) if(P.some(p=>x%p===0)){
      q[x%3][x%2]++;covered++;
    }
    let same=0,opp=0;
    for(let r=0;r<3;r++) for(let s=r+1;s<3;s++){
      same+=q[r][0]*q[s][0]+q[r][1]*q[s][1];
      opp+=q[r][0]*q[s][1]+q[r][1]*q[s][0];
    }
    let h=same===P.length&&opp===2*P.length;
    let z=P.length===1&&covered===3;
    if(h!==z) throw Error("rigidity");
    if(h) sat++;
    blocks++;
  }
}
if(count!==246015||equal!==2790||blocks!==153300||sat!==1730)
  throw Error("coverage");
console.log(count,equal,blocks,sat);
