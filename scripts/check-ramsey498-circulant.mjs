// Exact circulant preflight for R(5,5); not an unrestricted search.
function maskCensus(n) {
 const all=new Set();
 for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  const v=[0,a,b,c,d];let bits=0;
  for(let j=1;j<5;j++)for(let i=0;i<j;i++){const r=v[j]-v[i];bits|=1<<(Math.min(r,n-r)-1);}
  all.add(bits);
 }
 const mins=[...all].filter(b=>{for(let t=(b-1)&b;t;t=(t-1)&b)if(all.has(t))return false;return true;});
 const mask=(1<<Math.floor(n/2))-1;let nodes=0;
 function go(r,b){nodes++;
  for(let more=true;more;){
   more=false;
   for(const m of mins){
    const free=m&~(r|b);
    if(!((r&m)&&(b&m))&&!free)return null;
    if(free&&!(free&(free-1))){
     if(!(r&m)&&!(b&m))return null;
     if(!(r&m)){r|=free;more=true;}
     if(!(b&m)){b|=free;more=true;}
    }
   }
  }
  const z=mask&~(r|b),k=z&-z;
  return k?(go(r|k,b)??go(r,b|k)):r;
 }
 const red=go(1,0);
 if(red!==null&&[...all].some(m=>!(red&m)||!(~red&m)))throw Error("bad coloring");
 return {n,raw:all.size,min:mins.length,sat:red!==null,red,nodes};
}
const got = [41,42,43,44,45].map(maskCensus);
const expected = [[8434,654,true],[9061,766,false],[10437,924,false],
  [11231,1395,false],[12749,1200,false]];
if (JSON.stringify(got.map(({raw,min,sat})=>[raw,min,sat])) !== JSON.stringify(expected))
  throw Error("census changed");
console.log(JSON.stringify(got, null, 2));
