// Independent exact integer check of the shifted-upset density falsifier.
const check=(ok,msg)=>{if(!ok)throw Error(msg)};
const C=(n,k)=>{if(k<0||k>n)return 0n;let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x};
function lowerShadow(n,k,m){
  let out=0n;
  for(let j=k;m>0n&&j>0;j--){
    let t=n;while(C(t,j)>m)t--;
    m-=C(t,j);out+=C(t,j-1);n=t-1;
  }
  check(m===0n,"invalid binomial representation");
  return out;
}
function rank(n,x){
  let r=1n,last=0;
  for(let i=0;i<x.length;i++){
    for(let v=last+1;v<x[i];v++)r+=C(n-v,x.length-1-i);
    last=x[i];
  }
  return r;
}
const n=31,P=2146910774n;
const q=Array.from({length:n+1},(_,j)=>j<4?0n:j===4?C(n,j)/4n:j===5?C(n,j)/2n:j===6?3n*C(n,j)/4n:C(n,j));
check(q[4]===7866n&&q[5]===84955n&&q[6]===552210n,"layer counts");
const shadows=[lowerShadow(n,27,q[4]),lowerShadow(n,26,q[5])];
check(shadows[0]===52905n&&shadows[1]===427727n,"upper shadows");
check(shadows[0]<=q[5]&&shadows[1]<=q[6],"lex upset");
check(lowerShadow(n,27,q[4]+1n)===52913n&&lowerShadow(n,26,q[5]+1n)===427735n,"ceil controls");
const weight=j=>j<4?0:j===4?1:j===5?2:j===6?3:4;
let tuples=0;
function partitions(js,left,lo){
  if(js.length===5){tuples++;check(js.reduce((s,j)=>s+weight(j),0)<=16,"quarter profile");return;}
  for(let j=lo;j<=left;j++)partitions([...js,j],left-j,j);
}
partitions([],n,0);
const total=q.reduce((s,v)=>s+v,0n);
check(total===2147186030n&&total-P===275256n,"method gap");
const blocks=[[1,2,3,4],[5,6,7,8,9,10],[11,12,13,14,15,16,17],[18,19,20,21,22,23,24],[25,26,27,28,29,30,31]];
check(new Set(blocks.flat()).size===31&&blocks.every(b=>rank(n,b)<=q[b.length]),"five-matching negative control");
// Correct 5m+2 candidate: two marked points, score >=m+1.
function markedCount(m,t){
 let n=5*m+2,a=0n;
 for(let i=0;i<=2;i++)for(let j=0;j<=n-2;j++)
  if(j+2*i>=t)a+=C(2,i)*C(n-2,j);
 return a;
}
const counts=[3,4,5,6].map(m=>markedCount(m,m+1));
check(counts.every((v,i)=>v===[130464n,4187685n,134144044n,4294134756n][i]),"corrected candidate counts");
check(markedCount(3,5)!==counts[0],"threshold typo control");
check([3,4,5,6].every(m=>5*(m+1)>5*m+4),"no-five weight budget");

// Independent direct enumeration: a set is in the upper shadow of an
// initial lex segment iff its lex-smallest j-subset is in that segment.
const table=Array.from({length:32},(_,n)=>Array.from({length:8},(_,k)=>Number(C(n,k))));
function rankSmall(x,j){
  let r=1,last=0;
  for(let i=0;i<j;i++){
    for(let v=last+1;v<x[i];v++)r+=table[31-v][j-1-i];
    last=x[i];
  }
  return r;
}
function directShadow(j,m){
  let cnt=0,seen=0;
  function walk(xs,lo){
    if(xs.length===j+1){seen++;if(rankSmall(xs,j)<=m)cnt++;return;}
    for(let v=lo;v<=31-(j+1-xs.length)+1;v++)walk([...xs,v],v+1);
  }
  walk([],1);
  check(seen===Number(C(31,j+1)),"direct full layer count");
  return BigInt(cnt);
}
check(directShadow(4,Number(q[4]))===shadows[0]&&directShadow(5,Number(q[5]))===shadows[1],"direct lex upper shadow check");
console.log(JSON.stringify({tuples,total:String(total),gap:String(total-P),shadows:shadows.map(String),counts:counts.map(String),matchingRanks:blocks.map(b=>String(rank(n,b)))}));
console.log('PASS: exact partition, lex-shadow, and candidate-count controls');
