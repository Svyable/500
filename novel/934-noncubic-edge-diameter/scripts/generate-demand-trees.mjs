// Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
// Independent arithmetic certificate generator; Lean checks every emitted tree.
// Usage from the proof directory: node scripts/generate-demand-trees.mjs > witness-data.json
import fs from 'node:fs';

const R=n=>Array.from({length:n},(_,i)=>i), pairs=xs=>xs.flatMap((x,i)=>xs.slice(i+1).map(y=>[x,y]));
const bit=i=>(1n<<BigInt(i)), has=(g,i)=>!!(g&bit(i)), add=(g,u,v)=>{let h=g.slice(); h[u]|=bit(v);h[v]|=bit(u);return h}, adds=(g,e)=>e.reduce((g,[u,v])=>add(g,u,v),g), nbr=(es,u)=>es.flatMap(([a,b])=>a===u?[b]:b===u?[a]:[]), sub=(a,b)=>Math.max(0,a-b);
function reach(g,u,k){let r=bit(u);for(let i=0;i<k;i++){let t=r;for(let j=0;j<32;j++)if(has(r,j))t|=g[j];r=t}return r}
const near=(g,u,v,k)=>has(reach(g,u,k),v);
function data(f){let ps=[...f.shared];for(let u=0;u<9;u++)for(let j=0;j<sub(sub(2,nbr(f.direct,u).length),nbr(f.shared,u).length);j++)ps.push([u]);
let g=adds(R(32).map(()=>0n),[...R(9).map(i=>[i,(i+1)%9]),...R(9).map(i=>[i,9+i]),...f.direct.map(([i,j])=>[9+i,9+j]),...ps.flatMap((r,u)=>r.map(v=>[18+u,9+v]))]);
const a2=ps.map(r=>r.reduce((m,k)=>m|bit((k+8)%9)|bit(k),0n)),a4=ps.map((_,u)=>{let r=reach(g,18+u,3);return R(9).reduce((m,i)=>has(r,i)||has(r,(i+1)%9)?m|bit(i):m,0n)});
return {g,q:ps.map(r=>r.length),a2,a4,P:ps.length,ps}}
function collisionWitness(g,root){let groups=new Map();function rec(a,b,dir,trail,k){if(k===0)return;for(let w=0;w<32;w++)if(w!==a&&has(g[b],w)){let t=[...trail,w],key=Math.min(b,w)*32+Math.max(b,w);if(!groups.has(key))groups.set(key,[]);groups.get(key).push([dir,t]);rec(b,w,dir,t,k-1)}}
let [u,v]=root;groups.set(Math.min(u,v)*32+Math.max(u,v),[[0,[]]]);rec(u,v,0,[],4);rec(v,u,1,[],4);
let ex=0,out=[];for(let ws of groups.values()){if(ws.length>1){let need=Math.min(ws.length,15-ex);if(need>1){out.push(...ws.slice(0,need));ex+=need-1}if(ex>=14)return out}}return null}
function stop(g,roots){for(let i=0;i<roots.length;i++){const w=collisionWitness(g,roots[i]);if(w)return [i,w]}return null}
function subsets(xs,k){if(k===0)return [[]];if(xs.length===0)return [];return [...subsets(xs.slice(1),k-1).map(s=>[xs[0],...s]),...subsets(xs.slice(1),k)]}
function localWitness(d,pp,g){let rem=d.q.map((q,u)=>sub(sub(3,q),nbr(pp,u).length)),avail=R(d.P).filter(u=>rem[u]>0),near3=R(d.P).map(u=>reach(g,18+u,3)),rows=[];
for(let k=0;k<=3;k++)for(let s of subsets(avail,k)){if(pairs(s).some(([u,v])=>has(near3[u],18+v)))continue;if(!s.every(u=> (d.a4[u]|nbr(pp,u).reduce((m,v)=>m|d.a2[v],0n)|s.filter(v=>v!==u).reduce((m,v)=>m|d.a2[v],0n))===511n)) continue;rows.push(s)}
for(let u=0;u<d.P;u++){let eligible=rows.filter(s=>s.includes(u));if(rem[u]===0)continue;if(rem[u]===1){if(eligible.length===0)return u;continue}if(rem[u]===2){if(!eligible.some(a=>eligible.some(b=>a.filter(v=>v!==u).every(v=>!b.filter(w=>w!==u).includes(v)))))return u;continue}return u}return null}
function scan(f,make=true){let d=data(f),es=pairs(R(d.P)),roots=[...R(9).map(i=>[i,(i+1)%9]),...R(9).map(i=>[i,9+i]),...f.direct.map(([u,v])=>[9+u,9+v])];let stats={visited:0,stop:0,leaf:0,invalid:0,branches:0,maxdepth:0},witnesses=[],lws=[];
function visit(i,pp,g,checkStop){stats.maxdepth=Math.max(stats.maxdepth,i);if(checkStop){stats.visited++;let h=stop(g,roots);if(h){stats.stop++;witnesses.push(h);return [0,h[0],h[1]]}}
if(i===es.length){stats.leaf++;let h=localWitness(d,pp,g);if(h===null)throw Error("live survivor "+JSON.stringify(pp));lws.push([pp,h]);return [1,h]}
let e=es[i],[a,b]=e;
let skip=visit(i+1,pp,g,false);
if(d.q[a]+nbr(pp,a).length>=3||d.q[b]+nbr(pp,b).length>=3||near(g,18+a,18+b,4)){stats.invalid++;return [2,skip]}
stats.branches++;let take=visit(i+1,[...pp,e],add(g,18+a,18+b),true);return [3,skip,take]}
let tree=visit(0,[],d.g,true);return {stats,tree,leaves:lws,ws:witnesses}}


function getDemands(f,d,es,base){let ds=[];const touch=(u,e)=>d.ps[u].some(v=>9+v===e[0]||9+v===e[1]);for(let [a,b] of pairs(base)){if(a.some(u=>b.some(v=>near(d.g,u,v,3))))continue;let c=es.map((e,i)=>[e,i]).filter(([[u,v],i])=>touch(u,a)&&touch(v,b)||touch(v,a)&&touch(u,b)).map(x=>x[1]);ds.push({a,b,c})}return ds.filter(({c:a},i)=>!ds.some(({c:b},j)=>j!==i&&b.length<=a.length&&b.every(x=>a.includes(x))&&(b.length<a.length||j<i)))}
function allDemand(f,d,es,base){return getDemands(f,d,es,base).map(x=>x.c)}
function scanDemand(f){let d=data(f),es=pairs(R(d.P)),roots=[...R(9).map(i=>[i,(i+1)%9]),...R(9).map(i=>[i,9+i]),...f.direct.map(([u,v])=>[9+u,9+v])],clauses=allDemand(f,d,es,roots),stats={visited:0,stop:0,leaf:0,invalid:0,branches:0,clauseReject:0};
function legal(g,pp,[a,b]){return d.q[a]+nbr(pp,a).length<3&&d.q[b]+nbr(pp,b).length<3&&!near(g,18+a,18+b,4)}
function visit(i,pp,g,ids,checkStop){if(checkStop)stats.visited++;
let c=clauses.findIndex(c=>!c.some(x=>ids.includes(x)||(x>=i)));if(c!==-1){stats.clauseReject++;return}
if(checkStop&&stop(g,roots)){stats.stop++;return}
if(i===es.length){stats.leaf++;let h=localWitness(d,pp,g);if(h===null)throw Error("survivor");return}
visit(i+1,pp,g,ids,false);if(legal(g,pp,es[i])){stats.branches++;let [a,b]=es[i];visit(i+1,[...pp,es[i]],add(g,18+a,18+b),[...ids,i],true)}else stats.invalid++}
visit(0,[],d.g,[],true);return {stats,clauses}}

function generateTree(f){let d=data(f),es=pairs(R(d.P)),roots=[...R(9).map(i=>[i,(i+1)%9]),...R(9).map(i=>[i,9+i]),...f.direct.map(([u,v])=>[9+u,9+v])],ds=getDemands(f,d,es,roots),stats={visited:0,stop:0,leaf:0,invalid:0,branches:0,clauseReject:0};
function legal(g,pp,[a,b]){return d.q[a]+nbr(pp,a).length<3&&d.q[b]+nbr(pp,b).length<3&&!near(g,18+a,18+b,4)}
function visit(i,pp,g,ids,checkStop){if(checkStop)stats.visited++;
let c=ds.findIndex(({c})=>!c.some(x=>ids.includes(x)||x>=i));if(c!==-1){stats.clauseReject++;return [1,ds[c].a,ds[c].b]}
if(checkStop){let h=stop(g,roots);if(h){stats.stop++;return [0,roots[h[0]]]} }
if(i===es.length){stats.leaf++;let h=localWitness(d,pp,g);if(h===null)throw Error("actual survivor candidate "+JSON.stringify(pp));return [2,h]}
let left=visit(i+1,pp,g,ids,false);if(legal(g,pp,es[i])){stats.branches++;let [a,b]=es[i];return [4,left,visit(i+1,[...pp,es[i]],add(g,18+a,18+b),[...ids,i],true)]}
stats.invalid++;return [3,left]}
return {stats,reqs:ds.map(({a,b})=>[a,b]),tree:visit(0,[],d.g,[],true),firstLegal:es.find(e=>legal(d.g,[],e))}}

const src=fs.readFileSync("C9NineFourModel.lean","utf8"),frames={};
for(const m of src.matchAll(/def f(\d+) : Frame := ⟨(\[[^\]]*\]),(\[[^\]]*\])⟩/g)){
  frames[+m[1]]={direct:JSON.parse(m[2].replaceAll("(","[").replaceAll(")","]")),shared:JSON.parse(m[3].replaceAll("(","[").replaceAll(")","]"))};
}
if(Object.keys(frames).length!==73)throw Error("expected exact 73 frames");
const ids=[1,2,6,11,13,14,15,21,23,30,33,36,38,41,42,43,46,53,56,59,62,69,71],out={};
for(const i of ids)out[i]=generateTree(frames[i]);
console.log(JSON.stringify(out));
