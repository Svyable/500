// Exact integer reduction: the bound is on the second-smallest even
// diagonal product, NOT the matrix entries. The third product is unbounded.
function check(ok,msg){if(!ok) throw new Error(msg);}
const sum=x=>x.reduce((s,v)=>s+v,0n),prod=x=>x.reduce((s,v)=>s*v,1n);
const e2=([a,b,c])=>a*b+a*c+b*c;
function factors(n){let xs=[];for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){if(n%p===0n){let e=0;while(n%p===0n){n/=p;e++;}xs.push([p,e]);}}if(n>1n)xs.push([n,1]);return xs;}
function divisors(n){let d=[1n];for(const [p,e] of factors(n)){const prev=d.slice();let q=1n;for(let i=1;i<=e;i++){q*=p;for(const v of prev)d.push(v*q);}}return d;}
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function isqrt(n){if(n<0n)throw Error("negative radicand");if(n<2n)return n;let a=n,b=(a+1n)/2n;while(b<a){a=b;b=(a+n/a)/2n;}return a;}
function reconstruct(x,y){
  if(prod(x)!==prod(y)||x.some(a=>y.some(b=>gcd(a,b)<2n)))return null;
  let partial=[[1n,1n,1n],[1n,1n,1n],[1n,1n,1n]];
  const valuations=(a,p)=>{let e=0;while(a%p===0n){a/=p;e++;}return e;};
  const fs=factors(prod(x));
  function next(i){
    if(i===fs.length) return partial.every(row=>row.every(a=>a>=2n))?partial.map(r=>r.slice()):null;
    const [p]=fs[i],r=x.map(a=>valuations(a,p)),c=y.map(a=>valuations(a,p));
    function distribute(row,col){
      if(row===3)return c.every(a=>a===0)?next(i+1):null;
      if(col===3)return r[row]===0?distribute(row+1,0):null;
      const lo=col===2?r[row]:row===2?c[col]:0;
      const hi=Math.min(r[row],c[col]);
      for(let e=lo;e<=hi;e++){
        r[row]-=e;c[col]-=e;partial[row][col]*=p**BigInt(e);
        const ans=distribute(row,col+1);
        partial[row][col]/=p**BigInt(e);r[row]+=e;c[col]+=e;
        if(ans)return ans;
      }
      return null;
    }
    return distribute(0,0);
  }
  const g=next(0);
  // even: (11,22,33), (12,23,31), (13,21,32)
  // odd:  (13,22,31), (12,21,33), (11,23,32)
  if(!g)return null;
  return [[g[0][2],g[1][1],g[2][0]],[g[2][1],g[0][0],g[1][2]],[g[1][0],g[2][2],g[0][1]]];
}
function terms(A){const [[a,b,c],[d,e,f],[g,h,i]]=A;return [[a*e*i,b*f*g,c*d*h],[c*e*g,b*d*i,a*f*h]];}
function checkMatrix(A){return A.flat().every(a=>a>=2n)&&sum(terms(A)[0])-sum(terms(A)[1])===1n&&sum(terms(A)[0].map(a=>a**3n))-sum(terms(A)[1].map(a=>a**3n))===1n;}
function paired(x,S,k){
  const q=(k-1n)*(S+1n),P=prod(x),out=[];
  for(const y of divisors(P)){
    if(y<8n||3n*y>S)continue;
    const v=S-y,p=P/y;
    if(y*v+p!==q)continue;
    const delta=v*v-4n*p;
    if(delta<0n)continue;
    const d=isqrt(delta);
    if(d*d!==delta||(v-d)%2n!==0n)continue;
    const z=(v-d)/2n,w=(v+d)/2n;
    if(y<=z)out.push([y,z,w]);
  }
  return out;
}
function search(B){
  let pairs=0,even=0,odd=0,grids=0,witness=null;
  for(let a=8n;a<=B;a++)for(let b=a;b<=B;b++){
    pairs++;const D=(a+b)*(a+b-1n)-a*b;
    for(const S of divisors(D)){
      const c=S-a-b+1n;if(c<b)continue;
      const x=[a,b,c],u=e2(x);check(u%S===0n,"divisor gate");
      even++;
      for(const y of paired(x,S,u/S)){
        check(sum(x)-sum(y)===1n&&prod(x)===prod(y),"linear/product");
        check(sum(x.map(v=>v**3n))-sum(y.map(v=>v**3n))===1n,"cubic");
        odd++;if(x.some(v=>y.some(w=>gcd(v,w)<2n)))continue;
        const A=reconstruct(x,y);if(A){grids++;check(checkMatrix(A),"reconstruction");witness=A;}
      }
    }
  }
  return {B:String(B),pairs,even,odd,grids,witness};
}
function selftest(){
  // Positive reconstruction control (not determinant-one): nine distinct primes.
  const a=[[2n,3n,5n],[7n,11n,13n],[17n,19n,23n]];
  const [x,y]=terms(a),b=reconstruct(x,y);
  check(b&&JSON.stringify(terms(b),(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify([x,y],(_,v)=>typeof v==="bigint"?String(v):v),"grid control");
  check(reconstruct([2n,3n,5n],[3n,5n,2n])===null,"nonfactorable margins");
  check(!checkMatrix([[2n,2n,3n],[2n,3n,2n],[3n,3n,5n]]),"det-only negative control");
}
selftest();
check(paired([8n,8n,9n],25n,9n).some(y=>y[0]===8n&&y[1]===8n&&y[2]===9n),'paired root control');
const result=search(250n);
check(result.pairs===29646&&result.even===195306&&result.odd===0&&result.grids===0,'recorded bounded result changed');

console.log(JSON.stringify(result,(_,v)=>typeof v==='bigint'?String(v):v));
console.log('PASS: exact bounded diagonal-product search and reconstruction controls');
