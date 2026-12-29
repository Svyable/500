#!/usr/bin/env node
// Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
// EXPLORATORY finite census for the #934 C9 outer graph, not a Lean certificate.
// No third-party dependencies. Graph rows are 32-bit bitsets; each operation
// normalizes to unsigned; all costs/degrees are bounded exact integers.
// See C9-EXPLORATION.md for assumptions, proof boundary, and reproduction.
const census=function census(m,t){
 const bits=i=>(1<<i)>>>0,near=(g,u,v,k)=>{let s=bits(u);for(let j=0;j<k;j++){let z=s;for(let a=s;a;a=(a&(a-1))>>>0)z=(z|g[31-Math.clz32(a&-a)])>>>0;if(z===s)break;s=z}return !!(s&bits(v))};
 const reps=m===8?[0,1,2,3,5,6,7,8]:[0,1,2,3,4,5,6,7,8],rep=i=>m===8&&i===4?0:i,raw=r=>Array.from({length:9},(_,i)=>i).filter(i=>rep(i)===r),ix=r=>9+reps.indexOf(r),baseN=9+m,base=Array(32).fill(0),cap0=reps.map(r=>3-raw(r).length);
 const add=(g,u,v)=>{g[u]=(g[u]|bits(v))>>>0;g[v]=(g[v]|bits(u))>>>0},del=(g,u,v)=>{g[u]=(g[u]&~bits(v))>>>0;g[v]=(g[v]&~bits(u))>>>0};
 for(let i=0;i<9;i++){add(base,i,(i+1)%9);add(base,i,ix(rep(i)))}
 let E=[];for(let i=0;i<reps.length;i++)for(let j=i+1;j<reps.length;j++)if(!near(base,ix(reps[i]),ix(reps[j]),4))E.push([reps[i],reps[j]]);
 let cores=[],rem=cap0.slice(),D=[];
 function dc(i){if(D.length===t){cores.push(D.map(x=>x.slice()));return}for(let j=i;j<E.length;j++){let[u,v]=E[j],a=reps.indexOf(u),b=reps.indexOf(v);if(rem[a]===0||rem[b]===0||near(base,ix(u),ix(v),4))continue;rem[a]--;rem[b]--;add(base,ix(u),ix(v));D.push([u,v]);dc(j+1);D.pop();del(base,ix(u),ix(v));rem[a]++;rem[b]++}}
 dc(0);
 const edgeKey=ds=>ds.map(([a,b])=>9*Math.min(a,b)+Math.max(a,b)).sort((a,b)=>a-b).map(x=>String(x).padStart(2,'0')).join(''); const canonical=m===9?cores.filter(ds=>Array.from({length:18},(_,i)=>edgeKey(ds.map(([u,v])=>[((i<9?u:-u)+i%9+9)%9,((i<9?v:-v)+i%9+9)%9]))).every(k=>k>=edgeKey(ds))):cores;
 let frames=[],counts={directCores:cores.length,canonicalCores:canonical.length,maskAttempts:0,demandPass:0,tariffPass:0};const slack=62*m-390-34*t,qtotal=3*m-9-2*t,outer=23-m,edgeCount=(3*outer-qtotal)/2;
 for(let ds of canonical){let g=base.slice(),slots=cap0.slice();for(let[u,v]of ds){add(g,ix(u),ix(v));slots[reps.indexOf(u)]--;slots[reps.indexOf(v)]--}
  let C=[];for(let a=0;a<reps.length;a++)for(let b=a+1;b<reps.length;b++)if(slots[a]&&slots[b]&&!near(g,ix(reps[a]),ix(reps[b]),3)){C.push([reps[a],reps[b]]);for(let c=b+1;c<reps.length;c++)if(slots[c]&&!near(g,ix(reps[a]),ix(reps[c]),3)&&!near(g,ix(reps[b]),ix(reps[c]),3))C.push([reps[a],reps[b],reps[c]])}
  let demand=[];for(let i=0;i<9;i++)for(let j=0;j<9;j++)if(![i,(i+1)%9].some(a=>[j,ix(rep(j))].some(b=>near(g,a,b,3))))demand.push([i,j]);
  function test(ms,h,cap,loss){counts.maskAttempts++;if(demand.some(([i,j])=>![i,(i+1)%9].some(a=>[j,ix(rep(j))].some(b=>near(h,a,b,3)))))return;counts.demandPass++;
    let parents=ms.map(a=>a.slice());for(let i=0;i<reps.length;i++)for(let j=0;j<cap[i];j++)parents.push([reps[i]]);
    let P=parents.length,Z=outer-P;if(Z<0||Z>6)return;let gg=h.slice();for(let i=ms.length;i<P;i++)add(gg,baseN+i,ix(parents[i][0]));
    const ell=parents.map(a=>a.flatMap(raw).length),q=parents.map(a=>a.length),d=q.map(a=>3-a),a2=parents.map(a=>a.flatMap(raw).reduce((x,j)=>x|bits(j)|bits((j+8)%9),0)),a4=parents.map((a,j)=>Array.from({length:9},(_,i)=>[i,(i+1)%9].some(v=>near(gg,v,baseN+j,3))?bits(i):0).reduce((x,y)=>x|y,0));
    const tariff=Array.from({length:9},(_,i)=>d.reduce((s,dd,j)=>s+dd*((a4[j]>>i&1)+2*(a2[j]>>i&1)),0));
    if(tariff.some(v=>v<edgeCount))return;counts.tariffPass++;
    const cost=slack/2-4*loss,rel=3*P-qtotal-3*Z;
    let E=[];for(let u=0;u<P;u++)for(let v=u+1;v<P;v++){let c=q[u]*ell[v]+q[v]*ell[u];if(d[u]&&d[v]&&c<=cost&&!near(gg,baseN+u,baseN+v,4))E.push([u,v,c])}
    frames.push({g:gg,parents,n:P,a2,a4,ell,q,rem:d,E,fr:{masks:ms,P,Z,rel,cost},ds});
  }
  function rec(i,ms,h,cap,loss){test(ms,h,cap,loss);for(let j=i;j<C.length;j++){let a=C[j],l=(a.length-1)*a.flatMap(raw).length;if(8*(loss+l)>slack||a.some(v=>cap[reps.indexOf(v)]<=0))continue;let valid=true;for(let u=0;u<a.length;u++)for(let v=u+1;v<a.length;v++)if(near(h,ix(a[u]),ix(a[v]),3))valid=false;if(!valid)continue;let k=h.slice(),cc=cap.slice();for(let v of a){cc[reps.indexOf(v)]--;add(k,ix(v),baseN+ms.length)}rec(j+1,[...ms,a],k,cc,loss+l)}}
  rec(0,[],g,slots,0);
 }
 return {counts,frames}
};
const ppScan=function(m,frames,limit=10000000){
 const bit=i=>(1<<i)>>>0, pop=m=>{let n=0;for(let a=m;a;a=(a&(a-1))>>>0)n++;return n},near=(g,u,v,k)=>{let s=bit(u);for(let l=0;l<k;l++){let t=s;for(let a=s;a;a=(a&(a-1))>>>0)t=(t|g[31-Math.clz32(a&-a)])>>>0;if(t===s)break;s=t}return !!(s&bit(v))};
 const bb=new Map;for(let Z=0;Z<=6;Z++){let E=[];for(let a=0;a<Z;a++)for(let b=a+1;b<Z;b++)E.push([a,b]);let tbl={};for(let mask=0;mask<(1<<E.length);mask++){let B=pop(mask);if(B>Math.min(Z<=5?Math.max(0,Z-1):6,Math.floor(3*Z/2)))continue;let g=Array(Z).fill(0),d=Array(Z).fill(0),ok=true,es=[];for(let i=0;i<E.length;i++)if(mask&(1<<i)){let[a,b]=E[i];if(d[a]===3||d[b]===3||near(g,a,b,4)){ok=false;break}d[a]++;d[b]++;g[a]|=1<<b;g[b]|=1<<a;es.push([a,b])}if(!ok)continue;let needs=d.map(x=>3-x).sort((a,b)=>a-b),k=needs.join(",");tbl[B]??={};tbl[B][k]=needs}bb.set(Z,tbl)}
 let all={frames:0,unfinished:0,nodes:0,pp:0,shapes:0,empty:0,hallFail:0,remain:0,res:[],per:[]};
 for(let x of frames){let {n,a2,a4,rem,E,fr}=x,g=x.g.slice(),cap=rem.slice(),ppN=Array(n).fill(0),by=Array.from({length:n},()=>[]),costMap=Array.from({length:n},()=>Array(n).fill(-1));for(let[u,v,c]of E){by[u].push([v,c]);by[v].push([u,c]);costMap[u][v]=costMap[v][u]=c}
  const minPP=Math.max(0,fr.rel/2),maxPP=fr.rel/2+(fr.Z<=5?Math.max(0,fr.Z-1):6);let A={nodes:0,pp:0,shapes:0,empty:0,hallFail:0,remain:0,cutoff:false};let chosen=[];
  const orArc=u=>{let s=0;for(let m=ppN[u];m;m=(m&(m-1))>>>0)s|=a2[31-Math.clz32(m&-m)];return s}
  const checkArc=(last,cost)=>{for(let [a,b]of chosen){let base=a4[a]|a4[b]|(orArc(a)&511)|(orArc(b)&511); // remove endpoints' own a2 contribution: they are subsumed by a4 at same endpoint; so OR safe and exact
    if(base===511)continue;if(b<=last||!cap[b])return false;let ok=false;for(let [v,c]of by[b])if(v>last&&v!==b&&cap[v]>0&&cost+c<=fr.cost&&!(ppN[b]&(1<<v))&&!near(g,(9+m)+b,(9+m)+v,4)&&(base|a2[v])===511){ok=true;break}if(!ok)return false}return true}
  const checkCross=(last)=>{
   let valid=Array(n).fill(false),avail=0,close=Array(n).fill(0),arc=Array(n).fill(0);
   for(let u=0;u<n;u++)if(cap[u]){avail|=1<<u;valid[u]=true;arc[u]=a4[u]|orArc(u);if(u>last)for(let [v,c]of by[u])if(v>last&&cap[v]>0&&!near(g,(9+m)+u,(9+m)+v,4))arc[u]|=a2[v]}
   for(let u=0;u<n;u++)if(valid[u])for(let v=u+1;v<n;v++)if(valid[v]&&near(g,(9+m)+u,(9+m)+v,3)){close[u]|=1<<v;close[v]|=1<<u}
   for(let u=0;u<=last;u++)if(valid[u]){
     let options=[];
     const check=(mask)=>{let all=mask|(1<<u),m=0;for(let a=all;a;a=(a&(a-1))>>>0)m|=a2[31-Math.clz32(a&-a)];for(let a=all;a;a=(a&(a-1))>>>0){let v=31-Math.clz32(a&-a);if((arc[v]|m)!==511)return false}return true};
     if(check(0)) options.push(0);
     for(let v=0;v<n;v++)if(v!==u&&valid[v]&&!(close[u]&(1<<v))){if(check(1<<v))options.push(1<<v);for(let w=v+1;w<n;w++)if(w!==u&&valid[w]&&!(close[u]&(1<<w))&&!(close[v]&(1<<w))&&check((1<<v)|(1<<w)))options.push((1<<v)|(1<<w))}
     if(!options.length)return false;if(cap[u]>=2&&!options.some(a=>options.some(b=>(a&b)===0)))return false;
   }return true
  }
  function leaf(){A.pp++;let B=chosen.length-fr.rel/2,tbl=bb.get(fr.Z)[B]??{};let patterns=Object.values(tbl);if(!patterns.length)return;
   let dom=Array.from({length:4},()=>[]),sup=Array(4).fill(0),avail=0,close=Array(n).fill(0);for(let u=0;u<n;u++)if(cap[u]>0){avail|=1<<u;for(let v=u+1;v<n;v++)if(cap[v]>0&&near(g,(9+m)+u,(9+m)+v,3)){close[u]|=1<<v;close[v]|=1<<u}}
   dom[0].push(0);let pcArc=Array.from({length:n},(_,u)=>a4[u]|orArc(u));function addDom(mask,k){let sum=0;for(let m=mask;m;m=(m&(m-1))>>>0)sum|=a2[31-Math.clz32(m&-m)];for(let m=mask;m;m=(m&(m-1))>>>0){let u=31-Math.clz32(m&-m);if((pcArc[u]|sum)!==511)return}dom[k].push(mask);sup[k]|=mask}
   for(let u=0;u<n;u++)if(cap[u]>0){addDom(1<<u,1);for(let v=u+1;v<n;v++)if(cap[v]>0&&!(close[u]&(1<<v))){addDom((1<<u)|(1<<v),2);for(let w=v+1;w<n;w++)if(cap[w]>0&&!(close[u]&(1<<w))&&!(close[v]&(1<<w)))addDom((1<<u)|(1<<v)|(1<<w),3)}}
   for(let needs of patterns){A.shapes++;if(needs.some(k=>!dom[k].length)){A.empty++;continue}let bad=false;for(let U=1;U<(1<<fr.Z);U++){let demand=0,rows=Array(n).fill(0);for(let b=0;b<fr.Z;b++)if(U&(1<<b)){let k=needs[b];demand+=k;for(let m=sup[k];m;m=(m&(m-1))>>>0)rows[31-Math.clz32(m&-m)]++}let capacity=rows.reduce((s,c,u)=>s+Math.min(cap[u],c),0);if(capacity<demand){bad=true;break}}if(bad){A.hallFail++;continue}A.remain++;all.res.push({direct:x.ds,masks:fr.masks,pp:chosen.map(a=>a.slice()),needs,cap:cap.slice(),dom,parents:x.parents,fr})}
  }
  function dfs(u,cost){if(++A.nodes>limit){A.cutoff=true;return}if(cost>fr.cost||chosen.length>maxPP)return;let sum=0;for(let i=u;i<n;i++)sum+=cap[i];if(chosen.length+Math.floor(sum/2)<minPP)return;if(u===n){if(chosen.length>=minPP&&checkArc(n,cost))leaf();return}
   const possible=by[u].filter(([v,c])=>v>u&&cap[v]>0&&cost+c<=fr.cost&&!near(g,(9+m)+u,(9+m)+v,4));
   const add=(v)=>{g[(9+m)+u]=(g[(9+m)+u]|bit((9+m)+v))>>>0;g[(9+m)+v]=(g[(9+m)+v]|bit((9+m)+u))>>>0;ppN[u]|=1<<v;ppN[v]|=1<<u;cap[u]--;cap[v]--;chosen.push([u,v])};
   const del=(v)=>{g[(9+m)+u]=(g[(9+m)+u]&~bit((9+m)+v))>>>0;g[(9+m)+v]=(g[(9+m)+v]&~bit((9+m)+u))>>>0;ppN[u]&=~(1<<v);ppN[v]&=~(1<<u);cap[u]++;cap[v]++;chosen.pop()};
   if(checkArc(u,cost)&&checkCross(u))dfs(u+1,cost);
   if(!cap[u])return;
   for(let i=0;i<possible.length;i++){let[v,c]=possible[i];add(v);if(checkArc(u,cost+c)&&checkCross(u))dfs(u+1,cost+c);if(cap[u]>0)for(let j=i+1;j<possible.length;j++){let[w,d]=possible[j];if(cap[w]<=0||cost+c+d>fr.cost||near(g,(9+m)+u,(9+m)+w,4))continue;add(w);if(checkArc(u,cost+c+d)&&checkCross(u))dfs(u+1,cost+c+d);del(w)}del(v);if(A.cutoff)return}
  }
  dfs(0,0);all.frames++;if(A.cutoff)all.unfinished++;for(let k of ["nodes","pp","shapes","empty","hallFail","remain"])all[k]+=A[k];all.per.push({direct:x.ds,masks:fr.masks,stats:A})
 }
 return all;
};
const crossScan=function(m,rows){
 const reps=m===8?[0,1,2,3,5,6,7,8]:[0,1,2,3,4,5,6,7,8],rep=i=>m===8&&i===4?0:i,ix=r=>9+reps.indexOf(r),raw=r=>Array.from({length:9},(_,i)=>i).filter(i=>rep(i)===r),bit=i=>(1<<i)>>>0,mod=i=>(i+9)%9;const near=(g,u,v,k)=>{let s=bit(u);for(let l=0;l<k;l++){let t=s;for(let a=s;a;a=(a&(a-1))>>>0)t=(t|g[31-Math.clz32(a&-a)])>>>0;if(t===s)break;s=t}return !!(s&bit(v))};
 let stats={rows:0,bbGraphs:0,nodes:0,leaf:0,actual:0,remaining:[]};let bbCache=new Map;
 function bbShapes(needs){let key=needs.join(",");if(bbCache.has(key))return bbCache.get(key);let n=needs.length,degree=needs.map(k=>3-k),es=[],g=Array(n).fill(0),deg=Array(n).fill(0),E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);let ans=[];function rec(i){if(i===E.length){if(deg.every((v,j)=>v===degree[j]))ans.push(es.map(x=>x.slice()));return}let[a,b]=E[i];if(deg[a]+(n-1-b+1)<degree[a])return;rec(i+1);if(deg[a]>=degree[a]||deg[b]>=degree[b]||near(g,a,b,4))return;deg[a]++;deg[b]++;g[a]|=1<<b;g[b]|=1<<a;es.push([a,b]);rec(i+1);es.pop();g[a]&=~(1<<b);g[b]&=~(1<<a);deg[a]--;deg[b]--}rec(0);bbCache.set(key,ans);return ans}
 for(let r of rows){stats.rows++;let n=r.parents.length,Z=r.needs.length,z0=(9+m)+n;let G=Array(32).fill(0),add=(g,u,v)=>{g[u]=(g[u]|bit(v))>>>0;g[v]=(g[v]|bit(u))>>>0},del=(g,u,v)=>{g[u]=(g[u]&~bit(v))>>>0;g[v]=(g[v]&~bit(u))>>>0};for(let i=0;i<9;i++){add(G,i,(i+1)%9);add(G,i,ix(rep(i)))}for(let[a,b]of r.direct)add(G,ix(a),ix(b));let a2=[];for(let [j,parentSet]of r.parents.entries()){for(let p of parentSet)add(G,(9+m)+j,ix(p));let k=0;for(let x of parentSet.flatMap(raw))k|=1<<x|1<<mod(x-1);a2.push(k)}for(let[a,b]of r.pp)add(G,(9+m)+a,(9+m)+b);let graphs=bbShapes(r.needs);for(let BB of graphs){stats.bbGraphs++;let g=G.slice(),bn=Array.from({length:Z},()=>[]),left=r.cap.slice(),chosen=Array(Z).fill(-1),selection=Array(Z).fill(0);for(let[a,b]of BB){add(g,z0+a,z0+b);bn[a].push(b);bn[b].push(a)}
  function dfs(b){stats.nodes++;if(b===Z){stats.leaf++;if(left.every(x=>x===0)){let es=[];for(let u=0;u<32;u++)for(let v=u+1;v<32;v++)if(g[u]&bit(v))es.push([u,v]);let far=false,witness=null;for(let i=0;i<es.length&&!far;i++)for(let j=i+1;j<es.length;j++){let[a,c]=es[i],[d,e]=es[j];if(!near(g,a,d,3)&&!near(g,a,e,3)&&!near(g,c,d,3)&&!near(g,c,e,3)){far=true;witness=[es[i],es[j]];break}}if(!far)stats.actual++;stats.remaining.push({direct:r.direct,masks:r.masks,pp:r.pp,BB,cross:selection.slice(),far,witness})}return}
   for(let mask of r.dom[r.needs[b]]){let p=[];let a=0;for(let m=mask;m;m=(m&(m-1))>>>0){let u=31-Math.clz32(m&-m);p.push(u);a|=a2[u]}if(p.some(u=>!left[u]))continue;if(bn[b].some(k=>k<b&&(chosen[k]|a)!==511))continue;let inserted=[];let ok=true;for(let u of p){if(near(g,z0+b,(9+m)+u,4)){ok=false;break}add(g,z0+b,(9+m)+u);left[u]--;inserted.push(u)}if(ok){chosen[b]=a;selection[b]=mask;dfs(b+1);chosen[b]=-1;selection[b]=0}for(let u of inserted){del(g,z0+b,(9+m)+u);left[u]++}}
  }dfs(0)
 }
 }return stats
};
function run(m,t,limit=300000){
  if (!((m===8&&t>=0&&t<=2)||(m===9&&t>=0&&t<=4)) || !Number.isInteger(t)) throw Error("Supported exploratory cases: m8/t0..2, m9/t0..4.");
  const c=census(m,t);
  const key=(ms,s=0,f=0)=>ms.map(a=>a.reduce((z,v)=>z|1<<(((f?-v:v)+s+9)%9),0)).sort((a,b)=>a-b).map(x=>String(x).padStart(3,"0")).join("");
  let fs=c.frames;
  if(m===9&&t===0) fs=fs.filter(x=>Array.from({length:18},(_,i)=>key(x.fr.masks,i%9,i>=9)).every(k=>k>=key(x.fr.masks)));
  // Dropping frames which cannot pay for even the minimum number of PP edges is safe.
  const beforeCost=fs.length;
  fs=fs.filter(x=>2*Math.max(0,x.fr.rel/2)<=x.fr.cost);
  let total={frames:0,unfinished:0,nodes:0,pp:0,shapes:0,empty:0,hallFail:0,remain:0,crossRows:0,crossBBGraphs:0,crossNodes:0,crossLeaves:0,actualNoFar:0,cutoff:[],witnessSample:[]};
  // Batches avoid retaining a large list of full graph/control witnesses.
  for(let j=0;j<fs.length;j+=100){let r=ppScan(m,fs.slice(j,j+100),limit),s=crossScan(m,r.res);
    for(let k of ["frames","unfinished","nodes","pp","shapes","empty","hallFail","remain"])total[k]+=r[k];
    total.crossRows+=s.rows;total.crossBBGraphs+=s.bbGraphs;total.crossNodes+=s.nodes;total.crossLeaves+=s.leaf;total.actualNoFar+=s.actual;
    total.cutoff.push(...r.per.filter(y=>y.stats.cutoff)); if(total.witnessSample.length<10)total.witnessSample.push(...s.remaining.slice(0,10-total.witnessSample.length));
  }
  return {m,t,census:c.counts,canonicalAfterTariff:beforeCost,afterCost:fs.length,...total};
}
const [m,t,limit]=process.argv.slice(2).map(Number);
if(!Number.isInteger(m)||!Number.isInteger(t)|| (limit!==undefined&&(!Number.isInteger(limit)||limit<1))) {
  console.error("Usage: node c9-exploration.mjs <8|9> <unordered direct edges> [per-frame node cap]");
  process.exit(2);
}
const record=run(m,t,limit??300000);
console.log(JSON.stringify(record,null,2));
if(record.unfinished||record.actualNoFar)process.exitCode=1;
