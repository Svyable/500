#!/usr/bin/env node
"use strict";
// Exact finite replay. No optimization solver. Run the existing e14 row
// validity checker first: python3 novel/e14-4-kleitman/check_e14.py
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
function requireTrue(c, m) { if (!c) throw Error(m); }
const file = path.resolve(__dirname,"../e14-4-kleitman/cert.json");
const raw = fs.readFileSync(file);
const blob = crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
requireTrue(blob==="af44f048643fe97d58efddef2f781f82736e128b","unexpected source certificate; re-audit");
const cert=JSON.parse(raw.toString("utf8"));
const pc=m=>{let a=0;while(m){m&=m-1;a++;}return a;};
const small=Array.from({length:16384},(_,i)=>i).filter(i=>pc(i)<=4);
const val=new Map(),coef=new Map(small.map(m=>[m,0]));
const cs=[];
let rhs=0;
requireTrue(cert.D===1000 && small.length===1471 && cert.rows.length===1404,"certificate dimensions");
for(const r of cert.rows){
  requireTrue(["mono_shift","pair","triple","upper"].includes(r.kind),"row kind");
  requireTrue(Number.isSafeInteger(r.weight)&&r.weight>0&&Number.isSafeInteger(r.rhs),"row weight/rhs");
  const map=new Map();
  for(const [i,m] of r.masks.entries()){
    requireTrue(coef.has(m),"non-small mask");
    const c=r.kind==="mono_shift"&&i===1?-1:1;
    map.set(m,(map.get(m)||0)+c);
    coef.set(m,coef.get(m)+c*r.weight);
  }
  rhs+=r.weight*r.rhs;
  cs.push({terms:[...map].filter(([m,c])=>c),rhs:r.rhs,eq:r.weight>18});
}
requireTrue(rhs===1079018 && cert.rhs_total===rhs && Math.min(...coef.values())===1000,"dual budget");
requireTrue(rhs-1000*1079===18,"extremal slack");
requireTrue(cs.filter(c=>c.eq).length===1381,"strong rows");
for(const m of small) for(let j=0;j<14;j++) if(m>>j&1)
  for(let i=0;i<j;i++) if(!(m>>i&1))
    cs.push({terms:[[m,1],[m^(1<<i)^(1<<j),-1]],rhs:0,eq:false});
requireTrue(cs.length===28613,"row count");
const P=m=>+(pc(m)+(m&1)>=4);
for(const r of cs){
  const v=r.terms.reduce((s,[m,c])=>s+c*P(m),0);
  requireTrue(v<=r.rhs&&(!r.eq||v===r.rhs),"positive control P");
}
for(const [m,c] of coef) if(c>1018) val.set(m,0);
let stages=[];
for(let iter=0;iter<=1471;iter++){
  const start=val.size;
  for(const row of cs) for(const [m,c] of row.terms){
    if(val.has(m))continue;
    const possible=[0,1].filter(v=>{
      let lo=c*v,hi=c*v;
      for(const [k,d] of row.terms){
        if(k===m)continue;
        if(val.has(k)){lo+=d*val.get(k);hi+=d*val.get(k);}
        else{lo+=Math.min(0,d);hi+=Math.max(0,d);}
      }
      return lo<=row.rhs&&(!row.eq||hi>=row.rhs);
    });
    requireTrue(possible.length>0,"inconsistent candidate");
    if(possible.length===1)val.set(m,possible[0]);
  }
  stages.push(val.size);
  if(start===val.size)break;
}
requireTrue(JSON.stringify(stages)===JSON.stringify([731,1080,1225,1419,1471,1471]),"propagation drift");
requireTrue(small.every(m=>val.get(m)===P(m)),"classification failure");
console.log("PASS e14 shifted equality",stages.join(","));

// Rational bounds for trifference: no floating-point comparisons.
function coeff(n){
  const a=2n*n*28n**n*16n**n+256n*15n**n*29n**n;
  const ad=29n**n*16n**n;
  const b=2n*n*29n**n, bd=30n**n;
  return [a,ad,b,bd];
}
const [a,ad,b,bd]=coeff(73n);
requireTrue(5n*a<68n*ad,"A73");
requireTrue(10n*b<123n*bd,"B73");
requireTrue(197n**2n*32n*73n > 4n*(32n*148n)**2n,"threshold square");
const [aa,aaD,bb,bbD]=coeff(72n);
requireTrue((32n*bbD-bb)**2n*32n*72n*aaD**2n <
  (32n*(16n*aaD+aa))**2n*bbD**2n,"72 quadratic boundary");
console.log("PASS trifference threshold and method boundary");
