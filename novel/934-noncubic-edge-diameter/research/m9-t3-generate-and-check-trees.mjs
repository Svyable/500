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
function genTree(x,limit=200000){
 const bit=i=>(1<<i)>>>0,near=(g,u,v,k)=>{let s=bit(u);for(let j=0;j<k;j++){let z=s;for(let a=s;a;a=(a&(a-1))>>>0)z=(z|g[31-Math.clz32(a&-a)])>>>0;s=z}return !!(s&bit(v))},add=(g,u,v)=>{g[u]=(g[u]|bit(v))>>>0;g[v]=(g[v]|bit(u))>>>0},del=(g,u,v)=>{g[u]=(g[u]&~bit(v))>>>0;g[v]=(g[v]&~bit(u))>>>0};
 const P=x.n,Z=x.fr.Z,g=x.g.slice(),cap=x.rem.slice(),pn=Array.from({length:P},()=>[]),pp=[],base=[],positive=[];
 for(let i=0;i<9;i++)base.push([i,(i+1)%9]);for(let i=0;i<9;i++)base.push([i,9+i]);for(let [u,v]of x.ds)base.push([9+u,9+v]);
 for(let [u,ps]of x.parents.entries())for(let p of ps)positive.push([18+u,9+p]);
 let roots=[...base,...positive],allowed=[],reqs=[],reqSets=[];
 for(let u=0;u<P;u++)for(let v=u+1;v<P;v++)allowed.push([u,v]);
 const touch=(u,r)=>x.parents[u].some(i=>9+i===r[0]||9+i===r[1]);
 for(let i=0;i<base.length;i++)for(let j=i+1;j<base.length;j++){let A=base[i],B=base[j];if(A.some(u=>B.some(v=>near(g,u,v,3))))continue;reqs.push([A,B]);reqSets.push(new Set(allowed.map(([u,v],k)=>((touch(u,A)&&touch(v,B))||(touch(u,B)&&touch(v,A)))?k:-1).filter(k=>k>=0)))}
 let count=0,stats={coll:0,demand:0,arc:0,local:0,card:0,capacity:0,crossNodes:0,skip:0,fork:0};
 function coll([u,v]){let out=[32*Math.min(u,v)+Math.max(u,v)];function ends(u,v,k){if(!k)return;for(let a=g[v];a;a=(a&(a-1))>>>0){let w=31-Math.clz32(a&-a);if(w===u)continue;out.push(32*Math.min(v,w)+Math.max(v,w));ends(v,w,k-1)}}ends(u,v,4);ends(v,u,4);return out.length-new Set(out).size>13}
 function nearRows(){let rows=[[],[],[],[]],avail=[];for(let u=0;u<P;u++)if(cap[u]>0)avail.push(u);let a=x.a4.map((v,u)=>pn[u].reduce((s,w)=>s|x.a2[w],v));function row(ss){if(ss.every(u=>ss.reduce((s,v)=>v===u?s:s|x.a2[v],a[u])===511))rows[ss.length].push(ss)}
 row([]);for(let i=0;i<avail.length;i++){let u=avail[i];row([u]);for(let j=i+1;j<avail.length;j++){let v=avail[j];if(near(g,18+u,18+v,3))continue;row([u,v]);for(let k=j+1;k<avail.length;k++){let w=avail[k];if(!near(g,18+u,18+w,3)&&!near(g,18+v,18+w,3))row([u,v,w])}}}return rows}
 function canSelect(ds,rem,i=0){stats.crossNodes++;if(i===ds.length)return true;for(let s of ds[i]){if(s.some(u=>rem[u]<=0))continue;let rr=rem.slice();for(let u of s)rr[u]--;if(canSelect(ds,rr,i+1))return true}return false}
 function capacityFail(rows,B){let E=[],bbg=Array(32).fill(0),deg=Array(Z).fill(0);for(let u=0;u<Z;u++)for(let v=u+1;v<Z;v++)E.push([u,v]);function rec(i,b){if(b===B)return canSelect(deg.map(k=>rows[3-k]),cap);if(i===E.length||b+E.length-i<B)return false;if(rec(i+1,b))return true;let[u,v]=E[i];if(deg[u]>=3||deg[v]>=3||near(bbg,u,v,4))return false;deg[u]++;deg[v]++;add(bbg,u,v);let ok=rec(i+1,b+1);del(bbg,u,v);deg[u]--;deg[v]--;return ok}return !rec(0,0)}
 const pair=([u,v])=>"("+u+","+v+")",req=([a,b])=>"("+pair(a)+","+pair(b)+")";
 function final(){for(let [u,v] of pp.map(k=>allowed[k])){let a=pn[u].filter(w=>w!==v).reduce((s,w)=>s|x.a2[w],x.a4[u]),b=pn[v].filter(w=>w!==u).reduce((s,w)=>s|x.a2[w],x.a4[v]);if((a|b)!==511){stats.arc++;return "(.leaf (.arcFail "+pair([u,v])+"))"}}
 let rows=nearRows(),all=rows.flat();for(let u=0;u<P;u++){let r=cap[u];if(!r)continue;let elig=all.filter(s=>s.includes(u));let ok=r===1?elig.length!==0:r===2&&elig.some(a=>elig.some(b=>a.every(v=>v===u||!b.includes(v))));if(!ok){stats.local++;return "(.leaf (.localFail "+u+"))"}}
 let B=pp.length+3*(Z-2)-9;if(B<0){stats.card++;return "(.leaf .cardFail)"}
 if(capacityFail(rows,B)){stats.capacity++;return "(.leaf .capacityFail)"}
 throw Error("unrejected static row choice "+JSON.stringify({pp:pp.map(i=>allowed[i]),rem:cap.slice(),Z,B}))
 }
 function dfs(i,check){if(++count>limit)throw Error("node cap");
 if(check){let r=roots.find(coll);if(r){stats.coll++;return "(.collision "+pair(r)+")"}}
 let ri=reqSets.findIndex(a=>!pp.some(j=>a.has(j))&&![...a].some(j=>j>=i));if(ri>=0){stats.demand++;return "(.demand "+req(reqs[ri])+")"}
 if(i===allowed.length)return final();
 let [u,v]=allowed[i];let left=dfs(i+1,false);
 if(cap[u]<=0||cap[v]<=0||near(g,18+u,18+v,4)){stats.skip++;return "(.skip "+left+")"}
 cap[u]--;cap[v]--;add(g,18+u,18+v);pn[u].push(v);pn[v].push(u);pp.push(i);let right=dfs(i+1,true);pp.pop();pn[u].pop();pn[v].pop();del(g,18+u,18+v);cap[u]++;cap[v]++;stats.fork++;return "(.fork "+left+" "+right+")"
 }
 let tree=dfs(0,true);return{tree,reqs,count,stats}
}
function validateTree(x,cert){
 const P=x.n,Z=x.fr.Z,words=cert.tree.match(/\.\w+|\d+|[(),]/g)||[],reqs=cert.reqs;let j=0,checks=0;
 const expect=s=>{if(words[j++]!==s)throw Error("syntax "+s+" at "+j)};
 const num=()=>{let a=Number(words[j++]);if(!Number.isInteger(a)||a<0)throw Error("bad nat");return a};
 const pair=()=>{expect("(");let a=num();expect(",");let b=num();expect(")");return[a,b]};
 const req=()=>{expect("(");let a=pair();expect(",");let b=pair();expect(")");return[a,b]};
 function parse(){expect("(");let tag=words[j++],out={tag};
 if(tag===".collision")out.e=pair();else if(tag===".demand")out.req=req();else if(tag===".leaf"){if(words[j]==="("){expect("(");out.reason=words[j++];if(out.reason===".arcFail")out.e=pair();else if(out.reason===".localFail")out.u=num();else throw Error("bad reason");expect(")")}else out.reason=words[j++]}else if(tag===".skip")out.c=parse();else if(tag===".fork"){out.a=parse();out.b=parse()}else throw Error("bad tag "+tag);expect(")");return out}
 let root=parse();if(j!==words.length)throw Error("trailing");
 let bs=[],mandatory=[],E=[];for(let i=0;i<9;i++)bs.push([i,(i+1)%9]);for(let i=0;i<9;i++)bs.push([i,9+i]);for(let[u,v]of x.ds)bs.push([9+u,9+v]);mandatory=bs.concat(x.parents.flatMap((s,u)=>s.map(v=>[18+u,9+v])));for(let u=0;u<P;u++)for(let v=u+1;v<P;v++)E.push([u,v]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bit=i=>(1<<i)>>>0,near=(g,a,b,n)=>{let seen=new Set([a]);for(let j=0;j<n;j++)for(let u of [...seen])for(let v=0;v<32;v++)if(g[u]&bit(v))seen.add(v);return seen.has(b)};
 const touch=(u,e)=>x.parents[u].some(v=>e.includes(9+v)),met=(r,es)=>es.some(([u,v])=>(touch(u,r[0])&&touch(v,r[1]))||(touch(v,r[0])&&touch(u,r[1])));
 for(let r of reqs)if(!bs.some(e=>same(e,r[0]))||!bs.some(e=>same(e,r[1]))||r[0].some(a=>r[1].some(b=>near(x.g,a,b,3))))throw Error("invalid req")
 function collision(g,e){let counts=new Map;let ex=0;function add(u,v){let k=Math.min(u,v)*32+Math.max(u,v);if(counts.has(k))ex++;counts.set(k,1)}function walk(u,v,k){if(k===0)return;for(let w=0;w<32;w++)if(w!==u&&(g[v]&bit(w))){add(v,w);walk(v,w,k-1)}}add(...e);walk(...e,4);walk(e[1],e[0],4);return ex>13}
 const state=(pp,g)=>({pp,g,degree:Array.from({length:P},(_,u)=>pp.filter(e=>e.includes(u)).length)});
 function step(s,e){let[u,v]=e;if(x.q[u]+s.degree[u]>=3||x.q[v]+s.degree[v]>=3||near(s.g,18+u,18+v,4))return null;let g=s.g.slice();g[18+u]|=bit(18+v);g[18+v]|=bit(18+u);return state([...s.pp,e],g)}
 const neighbors=(pp,u)=>pp.flatMap(([a,b])=>a===u?[b]:b===u?[a]:[]);
 const cover=(s,u,excluded)=>neighbors(s.pp,u).filter(v=>v!==excluded).reduce((a,v)=>a|x.a2[v],x.a4[u]);
 function domains(s,k){let av=Array.from({length:P},(_,u)=>u).filter(u=>3-x.q[u]-s.degree[u]>0);let rs=[];function rec(i,row){if(row.length===k){if(row.every(u=>row.reduce((a,v)=>u===v?a:a|x.a2[v],cover(s,u,-1))===511))rs.push(row);return}for(let j=i;j<av.length;j++){let u=av[j];if(row.every(v=>!near(s.g,18+u,18+v,3)))rec(j+1,[...row,u])}}rec(0,[]);return rs}
 function local(s,u){let rem=3-x.q[u]-s.degree[u];if(rem===0)return true;let D=[0,1,2,3].flatMap(k=>domains(s,k)).filter(r=>r.includes(u));return rem===1?D.length>0:rem===2&&D.some(a=>D.some(b=>a.every(v=>v===u||!b.includes(v))))}
 function capacity(s){let B=Math.max(0,s.pp.length+3*(Z-2)-9),Es=[];for(let u=0;u<Z;u++)for(let v=u+1;v<Z;v++)Es.push([u,v]);let ds=[0,1,2,3].map(k=>domains(s,k)),rem=Array.from({length:P},(_,u)=>3-x.q[u]-s.degree[u]);function select(D,i,cap){if(i===D.length)return true;return D[i].some(r=>{if(r.some(u=>cap[u]===0))return false;let next=cap.map((c,u)=>c-(r.includes(u)?1:0));return select(D,i+1,next)})}
  function bb(i,n,g,deg){if(n===B)return select(deg.map(k=>ds[3-k]),0,rem);if(i===Es.length||n+Es.length-i<B)return false;if(bb(i+1,n,g,deg))return true;let[u,v]=Es[i];if(deg[u]>=3||deg[v]>=3||near(g,u,v,4))return false;let gg=g.slice(),dd=deg.slice();gg[u]|=bit(v);gg[v]|=bit(u);dd[u]++;dd[v]++;return bb(i+1,n+1,gg,dd)}
 return bb(0,0,Array(32).fill(0),Array(Z).fill(0))}
 function walk(node,i,s){checks++;switch(node.tag){case ".collision":return mandatory.some(e=>same(e,node.e))&&collision(s.g,node.e);case ".demand":return reqs.some(r=>same(r,node.req))&&!met(node.req,s.pp.concat(E.slice(i)));case ".leaf":if(i!==E.length)return false;switch(node.reason){case ".arcFail":{let[u,v]=node.e;return s.pp.some(e=>same(e,node.e))&&(cover(s,u,v)|cover(s,v,u))!==511}case ".localFail":return node.u<P&&!local(s,node.u);case ".cardFail":return s.pp.length+3*(Z-2)<9;case ".capacityFail":return !capacity(s);default:return false}
 case ".skip":return i<E.length&&step(s,E[i])===null&&walk(node.c,i+1,s);case ".fork":{if(i>=E.length)return false;let t=step(s,E[i]);return !!t&&walk(node.a,i+1,s)&&walk(node.b,i+1,t)}default:return false}}
 return {ok:walk(root,0,state([],x.g.slice())),checks}
}
const fs=census(9,3).frames;const out=fs.map((f,idx)=>{const t=genTree(f);const v=validateTree(f,t);if(!v.ok||v.checks!==t.count)throw Error('invalid cert '+idx);return {idx,...t}});console.log(JSON.stringify(out,null,2));
