// Run with node classify.js. Least significant digit is coordinate zero.
const N=177147, range=n=>Array.from({length:n},(_,i)=>i)
function check(b){if(!b)throw Error("certificate mismatch")}
const enc=v=>v.reduceRight((r,t)=>3*r+(t+3)%3,0)
const H=range(9).map(i=>{
  const a=i%3,b=Math.floor(i/3)
  return enc([a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b])
})
const digits=range(N).map(i=>range(11).map(j=>Math.floor(i/3**j)%3))
function add(a,b,s=1){
  let r=0
  for(let j=10;j>=0;j--)r=3*r+(digits[a][j]+s*digits[b][j]+3)%3
  return r
}
const norm=range(N).map(i=>add(i,H[digits[i][0]+3*digits[i][3]],-1))
const neg=range(N).map(i=>add(0,i,-1))
const swaps=[[0,4],[4,8],[8,9],[1,5],[2,6],[6,10],[3,7]]
const generators=swaps.map(([i,j])=>range(N).map(w=>
  norm[w+(digits[w][i]-digits[w][j])*(3**j-3**i)]))
generators.push(neg)
const orbit=w=>H.map(h=>add(w,h))
const masks=digits.map(v=>{
  const m=[0,0,0]
  v.forEach((d,i)=>m[d]|=1<<i)
  return m
})
function pool(C){
  let A=range(N)
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
    const x=masks[C[i]],y=masks[C[j]]
    const a=x[1]&y[2]|x[2]&y[1], b=x[0]&y[2]|x[2]&y[0], c=x[0]&y[1]|x[1]&y[0]
    A=A.filter(k=>a&masks[k][0]||b&masks[k][1]||c&masks[k][2])
    if(!A.length)return A
  }
  return A
}
function validate(C){
  check(new Set(C).size===C.length)
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)
    check(digits[C[i]].some((x,t)=>{
      const y=digits[C[j]][t],z=digits[C[k]][t]
      return x!==y&&x!==z&&y!==z
    }))
}
const seen=new Set(), first=new Set(), rows=[]
const key=(a,b)=>a*N+b
let count=0,live=0
const reps="00000111002 00000012012 00000110012 00000111012 00000112012 00000012112 00000110112 00000111112 00000001121 00000011121 00000010122 00000011122 00010011122 00010012122 00110012122 00000102120 00000100121 00000101121 00000102121 00000102122 00010102122 00020102122 00000110121 00000111121 00000112121 00000110122 00000111122 00000112122 00020112122 00100111121".split(" ")
for(const word of reps){
  const x=enc([...word].map(Number)),a=norm[x]
  check(!first.has(a))
  const stack=[a],before=first.size
  while(stack.length){
    const t=stack.pop()
    if(first.has(t))continue
    first.add(t)
    for(const g of generators)stack.push(g[t])
  }
  const D=H.concat(orbit(x))
  validate(D)
  const P=pool(D),ys=new Set(P.map(t=>norm[t]))
  check(P.length===9*ys.size)
  count+=(first.size-before)*ys.size
  for(const b of ys){
    if(seen.has(key(a,b)))continue
    const C=D.concat(orbit(b))
    validate(C)
    const Q=pool(C)
    check(Q.length===0||Q.length===9)
    if(Q.length){
      check(new Set(Q.map(t=>norm[t])).size===1)
      validate(C.concat(Q))
    }
    const start=seen.size, todo=[key(a,b)]
    while(todo.length){
      const t=todo.pop()
      if(seen.has(t))continue
      seen.add(t)
      const u=Math.floor(t/N),v=t%N
      todo.push(key(v,u),key(neg[u],add(v,u,-1)))
      for(const g of generators)todo.push(key(g[u],g[v]))
    }
    if(Q.length)live+=seen.size-start
    rows.push({C,Q,size:seen.size-start})
  }
}
const candidates=pool(H)
check(candidates.length===51408&&first.size===5712&&candidates.every(w=>first.has(norm[w])))
check(count===seen.size&&count===151872&&live===3456&&rows.length===39)
check(rows.filter(r=>r.Q.length).length===1)

function certificate(rows){
let out=`import Closure

namespace TrifferenceMoment.Rigidity
set_option maxHeartbeats 0
set_option maxRecDepth 10000

`
for(const [i,{C,Q,size}] of rows.entries()){
out+='-- Ordered pair orbit size '+size+'\n'
out+='def seed'+i+' : List Nat := '+JSON.stringify(C)+'\n'
if(Q.length===0){
out+='theorem closed'+i+' : pool seed'+i+' = 0 := by decide +kernel\n#print axioms closed'+i+'\n\n'
}else{
out+='def fourth : List Nat := '+JSON.stringify(Q)+'\n'
out+='theorem live : pool seed'+i+' = bits fourth := by decide +kernel\n'
out+='def witness := seed'+i+' ++ fourth\n'
out+=`theorem attained : witness.length = 36 ∧ witness.Nodup ∧
    (∀ w ∈ witness, w < 3^11) ∧ checkCode witness = true := by decide +kernel
#print axioms live
#print axioms attained

`
}}
return out+'end TrifferenceMoment.Rigidity\n'
}
const fs=require('node:fs')
check(fs.readFileSync(__dirname+'/Rigidity.lean','utf8')===certificate(rows))
console.log({types:rows.length,ordered:count,maximal27:(count-live)/2,extendible27:live/2,completions36:live/6})
