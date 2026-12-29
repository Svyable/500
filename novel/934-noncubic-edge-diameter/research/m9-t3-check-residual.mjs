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
function scanT3(x,{weighted=false,hall=false,limit=300000}={}){
 const bit=i=>(1<<i)>>>0,near=(g,u,v,k)=>{let s=bit(u);for(let j=0;j<k;j++){let z=s;for(let a=s;a;a=(a&(a-1))>>>0)z=(z|g[31-Math.clz32(a&-a)])>>>0;s=z}return !!(s&bit(v))};
 let g=x.g.slice(),P=x.n,roots=[];for(let i=0;i<32;i++)for(let j=i+1;j<32;j++)if(g[i]&bit(j))roots.push([i,j]);
 let demandRoots=roots.filter(([u,v])=>u<18&&v<18),cap=x.rem.slice(),pn=Array(P).fill(0),allowed=[],demands=[],count=0,cutoff=false,surv=null,prunes={coll:0,demand:0,local:0,arc:0,card:0,cost:0,hall:0};
 for(let u=0;u<P;u++)for(let v=u+1;v<P;v++)if(cap[u]&&cap[v]&&!near(g,18+u,18+v,4))allowed.push([u,v]);let touches=(u,r)=>r.some(j=>j>=9&&j<18&&x.parents[u].includes(j-9));
 for(let i=0;i<demandRoots.length;i++)for(let j=i+1;j<demandRoots.length;j++){let A=demandRoots[i],B=demandRoots[j];if(A.some(u=>B.some(v=>near(g,u,v,3))))continue;demands.push(new Set(allowed.map(([u,v],k)=>((touches(u,A)&&touches(v,B))||(touches(u,B)&&touches(v,A)))?k:-1).filter(k=>k>=0)))}
 let coll=([u,v])=>{let o=[32*Math.min(u,v)+Math.max(u,v)];function ends(u,v,k){if(!k)return;for(let a=g[v];a;a=(a&(a-1))>>>0){let w=31-Math.clz32(a&-a);if(w===u)continue;o.push(32*Math.min(v,w)+Math.max(v,w));ends(v,w,k-1)}}ends(u,v,4);ends(v,u,4);return o.length-new Set(o).size>13};
 let selected=[];
 let finalOK=(cost)=>{let avail=[];for(let u=0;u<P;u++)if(cap[u])avail.push(u);let rows=[],arc=x.a4.map((a,u)=>{let s=a;for(let b=pn[u];b;b=(b&(b-1))>>>0)s|=x.a2[31-Math.clz32(b&-b)];return s});let rel=x.fr.rel/2,Z=x.fr.Z,B=selected.length-rel;if(B<0||B>Math.min(Math.floor(3*Z/2),Z<=5?Math.max(0,Z-1):6)){prunes.card++;return false}
 if(selected.some(k=>{let [u,v]=allowed[k];return (arc[u]|arc[v])!==511})){prunes.arc++;return false}
 let row=(ss)=>{let sum=0;for(let u of ss)sum|=x.a2[u];if(ss.every(v=>(arc[v]|sum)===511))rows.push(ss.reduce((m,u)=>m|bit(u),0))};
 for(let a=0;a<avail.length;a++){let u=avail[a];row([u]);for(let b=a+1;b<avail.length;b++){let v=avail[b];if(near(g,u+18,v+18,3))continue;row([u,v]);for(let d=b+1;d<avail.length;d++){let w=avail[d];if(!near(g,u+18,w+18,3)&&!near(g,v+18,w+18,3))row([u,v,w])}}}
 let ok=avail.every(u=>{let rs=rows.filter(m=>m&bit(u));return cap[u]===1?rs.length>0:cap[u]===2&&rs.some(a=>rs.some(b=>(a&b&~bit(u))===0))});if(!ok){prunes.local++;return false}
 if(hall){let sup=Array(4).fill(0),exists=[true,false,false,false],pop=m=>{let n=0;for(let v=m;v;v=(v&(v-1))>>>0)n++;return n};for(let m of rows){let n=pop(m);exists[n]=true;sup[n]|=m}
  let possible=false;let be=[],bg=Array(Z).fill(0),bd=Array(Z).fill(0),bchosen=[];
  for(let a=0;a<Z;a++)for(let b=a+1;b<Z;b++)be.push([a,b]);
  function shape(){let r=bd.map(z=>3-z);if(r.some(k=>!exists[k]))return;
   for(let U=1;U<(1<<Z);U++){let demand=0,counts=Array(P).fill(0);for(let b=0;b<Z;b++)if(U&bit(b)){demand+=r[b];for(let m=sup[r[b]];m;m=(m&(m-1))>>>0)counts[31-Math.clz32(m&-m)]++}if(counts.reduce((v,c,u)=>v+Math.min(c,cap[u]),0)<demand)return}
   let upper=g.slice(),R=roots.concat(selected.map(k=>allowed[k].map(u=>18+u)));let off=18+P;
   let add=(u,v)=>{upper[u]=(upper[u]|bit(v))>>>0;upper[v]=(upper[v]|bit(u))>>>0};
   for(let [u,v] of bchosen){add(off+u,off+v);R.push([off+u,off+v])}
   for(let j=0;j<Z;j++)for(let m=sup[r[j]];m;m=(m&(m-1))>>>0)add(18+31-Math.clz32(m&-m),off+j);
   for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++)if(!R[i].some(u=>R[j].some(v=>near(upper,u,v,3))))return;
   // Full finite PB completion; all rows have the exact residual degree.
   let gg=g.slice(),left=cap.slice(),bn=Array.from({length:Z},()=>[]),arcs=Array(Z).fill(-1),choice=[];
   let add2=(u,v)=>{gg[u]=(gg[u]|bit(v))>>>0;gg[v]=(gg[v]|bit(u))>>>0};
   let del2=(u,v)=>{gg[u]=(gg[u]&~bit(v))>>>0;gg[v]=(gg[v]&~bit(u))>>>0};
   for(let [u,v]of bchosen){add2(off+u,off+v);bn[u].push(v);bn[v].push(u)}
   function cross(b){if(possible)return;if(b===Z){if(left.some(v=>v!==0))return;let rr=[];for(let u=0;u<32;u++)for(let v=u+1;v<32;v++)if(gg[u]&bit(v))rr.push([u,v]);
     for(let i=0;i<rr.length;i++)for(let j=i+1;j<rr.length;j++)if(!rr[i].some(u=>rr[j].some(v=>near(gg,u,v,3))))return;
     possible=true;return}
    let dom=r[b]===0?[0]:rows.filter(m=>pop(m)===r[b]);
    for(let mask of dom){let set=[];let arc=0;for(let m=mask;m;m=(m&(m-1))>>>0){let u=31-Math.clz32(m&-m);set.push(u);arc|=x.a2[u]}
      if(set.some(u=>left[u]<=0)||bn[b].some(k=>k<b&&(arcs[k]|arc)!==511))continue;
      let inserted=[],ok=true;for(let u of set){if(near(gg,18+u,off+b,4)){ok=false;break}add2(18+u,off+b);left[u]--;inserted.push(u)}
      if(ok){arcs[b]=arc;choice.push(mask);cross(b+1);choice.pop();arcs[b]=-1}
      for(let u of inserted){del2(18+u,off+b);left[u]++}
    }
   }cross(0)
  }
  function rec(i){if(possible)return;if(bchosen.length===B){shape();return}if(i===be.length||bchosen.length+be.length-i<B)return;
   rec(i+1);let [u,v]=be[i];if(bd[u]>=3||bd[v]>=3||near(bg,u,v,4))return;bd[u]++;bd[v]++;bg[u]|=bit(v);bg[v]|=bit(u);bchosen.push([u,v]);rec(i+1);bchosen.pop();bg[u]&=~bit(v);bg[v]&=~bit(u);bd[u]--;bd[v]--
  }rec(0);if(!possible){prunes.hall++;return false}
 }
 return true};
 function dfs(i,check,cost){if(++count>limit){cutoff=true;return}if(weighted&&cost>x.fr.cost){prunes.cost++;return}if(check&&roots.some(coll)){prunes.coll++;return}if(demands.some(s=>!selected.some(j=>s.has(j))&&![...s].some(j=>j>=i))){prunes.demand++;return}
 if(i===allowed.length){if(finalOK(cost))surv={pp:selected.map(k=>allowed[k]),cost,rem:cap.slice()};return}
 let [u,v]=allowed[i];dfs(i+1,false,cost);if(cutoff||surv)return;if(cap[u]&&cap[v]&&!near(g,18+u,18+v,4)){let cc=x.q[u]*x.ell[v]+x.q[v]*x.ell[u];g[18+u]|=bit(18+v);g[18+v]|=bit(18+u);pn[u]|=bit(v);pn[v]|=bit(u);cap[u]--;cap[v]--;selected.push(i);dfs(i+1,true,cost+cc);selected.pop();cap[u]++;cap[v]++;pn[u]&=~bit(v);pn[v]&=~bit(u);g[18+u]&=~bit(18+v);g[18+v]&=~bit(18+u)}}
 dfs(0,true,0);return{count,cutoff,surv,prunes}
}
const fs=census(9,3).frames;const ids=[35,145,146,194,198,200,208,212,217,220,229,232,339,347,349,351,356,358,361,363,366,368,369,370,371,372,373,389,392,409,416];const out=ids.map(idx=>({idx,...scanT3(fs[idx],{weighted:false,hall:true})}));console.log(JSON.stringify(out,null,2));if(out.some(r=>r.cutoff||r.surv))process.exitCode=1;
