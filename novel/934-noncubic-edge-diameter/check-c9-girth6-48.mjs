// Erdős 934 n=32, girth>=6, C9-rooted completion.
 // Exact integer finite search, not a Lean certificate.
 // Usage: node check-c9-girth6-48.mjs <spoke count 5..9> [direct start,end)
 const N=32, ALL=0xffffffff>>>0, B=i=>(1<<i)>>>0;
 function need(p,msg){if(!p)throw Error(msg)}
 function arr(x){const a=[];while(x){const t=(x&-x)>>>0;a.push(31-Math.clz32(t));x=(x^t)>>>0}return a}
 function bc(x){let n=0;while(x){x=(x&(x-1))>>>0;n++}return n}
 function reach(A,m,r){let z=m>>>0;for(let t=0;t<r;t++){let n=z;for(let x of arr(z))n=(n|A[x])>>>0;if(n===z)break;z=n}return z}
 function edges(A){let e=[];for(let i=0;i<N;i++)for(let j of arr(A[i]))if(i<j)e.push([i,j]);return e}
 function far(A){let e=edges(A);for(let [i,j] of e){let z=(~reach(A,B(i)|B(j),3))>>>0;for(let [u,v] of e)if((z&B(u))&&(z&B(v)))return true}return false}
 function add(A,u,v){A[u]|=B(v);A[v]|=B(u)}
 function del(A,u,v){A[u]^=B(v);A[v]^=B(u)}
 function girth(A,g){for(let [u,v] of edges(A)){del(A,u,v);let okay=!(reach(A,B(u),g-2)&B(v));add(A,u,v);if(!okay)return false}return true}
 function comb(n,k){let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a}
 function cycleDist(i,j){return Math.min((i-j+9)%9,(j-i+9)%9)}
 function partKey(ls){return ls.slice().sort((a,b)=>a-b).join(",")}
 function edgeKey(es){return es.map(([u,v])=>[Math.min(u,v),Math.max(u,v)].join(",")).sort().join(";")}
 function partitions(){let p=[];function rec(rem,ls){if(!rem){p.push(ls);return}let i=arr(rem)[0];for(let k=rem;k;k=(k-1)&rem){if(!(k&B(i))||bc(k)>3)continue;let a=arr(k);if(a.some((u,j)=>a.slice(0,j).some(v=>cycleDist(u,v)<4)))continue;rec(rem^k,ls.concat(k))}}rec(511,[]);let seen=new Set(),out=[];for(let x of p){if(seen.has(partKey(x)))continue;out.push(x);for(let r=0;r<9;r++)for(let s of[-1,1])seen.add(partKey(x.map(k=>arr(k).reduce((z,i)=>z|B((r+s*i+9)%9),0))))}need(p.length===76&&out.length===9,"partition count");return out}
 function directFrames(P){let m=P.length,A=new Uint32Array(N);for(let i=0;i<9;i++)add(A,i,(i+1)%9);for(let i=0;i<m;i++)for(let j of arr(P[i]))add(A,i+9,j);let opts=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(!(reach(A,B(i+9),4)&B(j+9)))opts.push([i+9,j+9]);let ds=[];function rec(k,E){if(k===opts.length){ds.push(E);return}let[u,v]=opts[k];rec(k+1,E);if(bc(A[u])<3&&bc(A[v])<3&&!(reach(A,B(u),4)&B(v))){add(A,u,v);rec(k+1,E.concat([[u,v]]));del(A,u,v)}}rec(0,[]);let maps=[];for(let r=0;r<9;r++)for(let s of[-1,1]){let f=P.map(p=>P.indexOf(arr(p).reduce((z,i)=>z|B((r+s*i+9)%9),0)));if(f.every(i=>i>=0))maps.push(f)}
 return ds.filter(E=>!maps.some(f=>edgeKey(E.map(([u,v])=>[f[u-9]+9,f[v-9]+9]))<edgeKey(E))).map(E=>({P,E,base:A}))
 }
 const stats={direct:0,labels:0,labelNodes:0,finished:0,nodes:0,pruneFar:0,pruneDegree:0,pruneGirth:0,initialFar:0,leaves:0,failDemand:0};
 function search(A,R){stats.nodes++;let live=R.reduce((s,x,i)=>x?(s|B(i))>>>0:s,0);if(!live){stats.leaves++;return far(A)?null:edges(A)}
 let cand=new Uint32Array(N);for(let i of arr(live))cand[i]=(live&~reach(A,B(i),4))>>>0;let E=edges(A);
 for(;;){for(let i of arr(live))if(bc(cand[i])<R[i]){stats.pruneDegree++;return null}
 let S=new Uint32Array(A);for(let i of arr(live))S[i]|=cand[i];let change=false;
 for(let[u,v]of E){let z=(~reach(S,B(u)|B(v),3))>>>0;for(let[i,j]of E)if((z&B(i))&&(z&B(j))){stats.pruneFar++;return null}for(let i of arr(z&live)){let c=(cand[i]&~z)>>>0;if(c!==cand[i]){cand[i]=c;change=true}}}
 if(!change)break}
 let u=arr(live).reduce((u,v)=>comb(bc(cand[v]),R[v])<comb(bc(cand[u]),R[u])?v:u);
 // Exact twins: exchangeable in current partial graph, not assumed final automorphisms.
 let group=new Map;for(let v of arr(cand[u])){let k=[R[v],A[v],(cand[v]|B(v))>>>0].join(":");if(!group.has(k))group.set(k,[]);group.get(k).push(v)}let groups=[...group.values()];
 function choose(i,k,ls){if(k<0)return null;if(i===groups.length){if(k!==0)return null;let a=new Uint32Array(A),r=R.slice();for(let v of ls){if(reach(a,B(u),4)&B(v)){stats.pruneGirth++;return null}add(a,u,v);r[u]--;r[v]--}need(r[u]===0&&r.every(n=>n>=0),"branch residual");return search(a,r)}
 for(let j=0;j<=Math.min(k,groups[i].length);j++){let w=choose(i+1,k-j,ls.concat(groups[i].slice(0,j)));if(w)return w}return null}
 return choose(0,R[u],[])}
 function processFrame({P,E,base}){stats.direct++;let m=P.length,C=9+m,A=new Uint32Array(base);for(let[u,v]of E)add(A,u,v);let core=edges(A),cap=Array.from({length:m},(_,i)=>3-bc(A[i+9]));
 // Every presently far core-edge/cycle-edge pair must get a new shared-child path.
 let req=[];for(let[u,v]of core)for(let j=0;j<9;j++){let z=B(j)|B((j+1)%9);if(!(reach(A,B(u)|B(v),3)&z)){let r=(u>=9?B(u-9):0)|(v>=9?B(v-9):0),s=0;for(let i=0;i<m;i++)if(P[i]&z)s|=B(i);need(!(r&s),"base near requirement");req.push([r,s])}}
 let gs=[];for(let k=1;k<B(m);k++){let a=arr(k);if(a.length<2||a.length>3||a.some(i=>!cap[i]))continue;if(a.some((u,i)=>a.slice(i+1).some(v=>reach(A,B(u+9),3)&B(v+9))))continue;let cov=req.reduce((z,[u,v],i)=>(k&u)&&(k&v)?z|(1n<<BigInt(i)):z,0n);gs.push({k,a,cov})}
 let all=(1n<<BigInt(req.length))-1n,bcbig=x=>{let n=0;while(x){x&=x-1n;n++}return n};gs.sort((a,b)=>bcbig(b.cov)-bcbig(a.cov)||b.a.length-a.a.length||a.k-b.k);let suffix=Array(gs.length+1).fill(0n);for(let j=gs.length-1;j>=0;j--)suffix[j]=suffix[j+1]|gs[j].cov;if(suffix[0]!==all){stats.failDemand++;return}
 function rec(k,covered,ls){stats.labelNodes++;if((covered|suffix[k])!==all)return;if(k===gs.length){if(covered!==all)return;let Y=ls.map(a=>a.slice());for(let i=0;i<m;i++)for(let j=0;j<cap[i];j++)Y.push([i]);if(Y.length>N-C)return;while(Y.length<N-C)Y.push([]);let Z=new Uint32Array(A);for(let j=ls.length;j<Y.length;j++)for(let i of Y[j])add(Z,C+j,9+i);stats.labels++;
 let R=Array.from(Z,x=>3-bc(x));need(R.slice(0,C).every(x=>x===0)&&R.every(x=>x>=0),"core degrees");let live=R.reduce((s,x,i)=>x?(s|B(i))>>>0:s,0),S=new Uint32Array(Z);for(let i of arr(live))S[i]|=live&~reach(Z,B(i),4);let EE=edges(Z);for(let[u,v]of EE){let z=(~reach(S,B(u)|B(v),3))>>>0;if(EE.some(([a,b])=>(z&B(a))&&(z&B(b)))){stats.initialFar++;stats.finished++;return}}
 let w=search(Z,R);if(w)throw Error("ACTUAL WITNESS "+JSON.stringify({P,E,Y,w}));stats.finished++;return}
 let {a,cov}=gs[k];rec(k+1,covered,ls);if(a.some(i=>cap[i]<=0))return;if(a.some((u,i)=>a.slice(i+1).some(v=>reach(A,B(u+9),3)&B(v+9))))return;let y=C+ls.length;for(let i of a){cap[i]--;add(A,y,i+9)}rec(k+1,covered|cov,ls.concat([a]));for(let i of a){del(A,y,i+9);cap[i]++}}
 rec(0,0n,[])}
 function controls(){let a=new Uint32Array(N);for(let i=0;i<10;i++)add(a,i,(i+1)%10);need(girth(a,6)&&far(a),"C10 far control");let b=new Uint32Array(N);for(let i=0;i<5;i++)add(b,i,(i+1)%5);need(!girth(b,6)&&!far(b),"C5 girth control");let d=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)d.push(B(i)|B(j));let syn=[];for(let i=0;i<d.length;i++)for(let j=i+1;j<d.length;j++)for(let k=j+1;k<d.length;k++)if((d[i]|d[j]|d[k])===63)syn.push([i,j,k]);need(syn.length===15,"GQ control");let z=new Uint32Array(N);for(let i=0;i<15;i++)for(let j of syn[i])add(z,i+15,j);need(edges(z).length===45&&girth(z,8)&&!far(z),"GQ exact noFar control");let h=new Uint32Array(N),r=Array(N).fill(0);for(let i=0;i<7;i++){add(h,i,7+(i+1)%7);add(h,i,7+(i+3)%7);r[i]=1;r[i+7]=1}let w=search(h,r);need(w&&w.length===21,"Heawood missing-matching completion positive control");let q=new Uint32Array(N);for(let [u,v] of w)add(q,u,v);need(girth(q,6)&&!far(q)&&Array.from(q).slice(0,14).every(x=>bc(x)===3),"actual accepted positive control");for(let k of Object.keys(stats))stats[k]=0}
 controls();let m=Number(process.argv[2]??8),F=partitions().filter(p=>p.length===m).flatMap(directFrames),lo=Number(process.argv[3]??0),hi=Math.min(F.length,Number(process.argv[4]??F.length));need(Number.isInteger(m)&&Number.isInteger(lo)&&Number.isInteger(hi)&&0<=lo&&lo<=hi,"args");
 for(let i=lo;i<hi;i++)processFrame(F[i]);
 need(stats.finished===stats.labels,"complete streaming check");console.log(JSON.stringify({m,canonicalFrames:F.length,lo,hi,...stats}));
