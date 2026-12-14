// Emit a Lean proof term. No numeric answers from JS are trusted.
// Index 2*i is the height, 2*i+1 its reflection in the horizontal midline.
const M = 90000, cut = 39975
const cols = p => [...p].flatMap((d,i)=>Array(+d).fill(i))
const ids = n => Array.from({length:n},(_,i)=>i)
const gold = [2,6,9,0,4,7,0,4,9,2,6]
const refl = [3,7,0,5,9,2,5,9,0,3,7]
function rows(x) {
  const cs=[]
  for(let i=0;i<x.length;i++) {
    if(i && x[i]===x[i-1]) {
      let k = i+1<x.length ? i+1 : i-2
      if(i>=2 && x[i]-x[i-2]<x[k]-x[i]) k=i-2
      const d=Math.abs(x[k]-x[i]), t=cut+d*M
      cs.push({abc:[d,d,0],t,idx:[2*i-1,2*i,2*i-2],
        code:'g.gap '+[i-1,i,k,d,t].join(' ')+' (by decide) rfl (Or.in'+(k>i?'l':'r')+' ⟨by decide, rfl⟩) rfl', fixed:true})
    }
    for(let j=i+1;j<x.length;j++) for(let k=j+1;k<x.length;k++) {
      const a=x[k]-x[j], b=x[k]-x[i], c=x[j]-x[i], t=cut+b*M
      if(a*c) cs.push({abc:[a,b,c],t,idx:[2*i,2*j+1,2*k],
        code:'g.test '+[i,j,k,a,b,c,t].join(' ')+' (by decide) (by decide) rfl rfl rfl rfl'})
    }
  }
  return cs
}
function search(x,goal) {
  let serial=0
  function node(deps,body) {return {id:'v'+(++serial),deps,body}}
  function visit(b,cs) {
    let branch, changed
    do {
      changed=false
      let min=Infinity
      branch=-1
      for(let h=0;h<cs.length;h++) {
        const {abc,t,idx,proof}=cs[h]
        const slack=s=>abc.reduce((sum,a,i)=>sum+a*b[idx[i]^s].n,-t)
        const l=slack(0),r=proof?-1:slack(1)
        if(l>=0 && r>=0) {
          if(Math.max(l,r)<min) {min=Math.max(l,r);branch=h}
          continue
        }
        if(!proof) {
          const s=l<0?0:1
          const deps=idx.map(i=>b[i^s])
          const fixed=node([cs[h].test,...deps],([row,...vs])=>'Or.resolve_'+(s?'right':'left')+' '+row+' (fun h => stop h '+vs.join(' ')+' rfl)')
          cs[h]={abc,t,idx:idx.map(i=>i^(1-s)),proof:fixed}
        }
        const row=cs[h]
        if(Math.max(l,r)<0) {
          return node([row.proof,...row.idx.map(i=>b[i])],v=>'False.elim (stop '+v.join(' ')+' rfl)')
        }
        for(let j=0;j<3;j++) if(abc[j]) {
          const i=row.idx[j],u=i^1
          const n=M-b[i].n+Math.ceil(Math.max(l,r)/abc[j])
          if(n>=b[u].n) continue
          const vs=[1,2].map(d=>b[row.idx[(j+d)%3]])
          const step=node([row.proof,...vs],([p,v,w])=>'cap '+n+' '+[''+p,'(rotate '+p+')','(rotate (rotate '+p+'))'][j]+' '+v+' '+w+' rfl rfl')
          b[u]={...step,n}
          changed=true
        }
      }
      if(goal) for(const z of [gold,refl]) {
        if(z.every((v,i)=>b[2*i].n<=10000*v+1000 && b[2*i+1].n<=M-10000*v+1000)) {
          return node(b.slice(),vs=>'Or.in'+(z===gold?'l':'r')+' ⟨'+z.map((v,i)=>'closeHeight '+10000*v+' '+vs[2*i]+' '+vs[2*i+1]+' rfl rfl').join(', ')+'⟩')
        }
      }
    } while(changed)
    if(branch<0) throw Error('unresolved '+x)
    const {abc,t,idx,test}=cs[branch]
    const children=[]
    for(let s=0;s<2;s++) {
      const sub=cs.slice(),proof=node([],null)
      sub[branch]={abc,t,idx:idx.map(i=>i^s),proof}
      const result=visit(b.slice(),sub)
      if(!collect(result).has(proof)) return result
      children.push({proof,result})
    }
    return {id:'v'+(++serial),deps:[test],children}
  }
  function collect(n,set=new Set()) {
    if(!set.has(n)) {
      set.add(n)
      n.deps.forEach(d=>collect(d,set))
      if(n.children) n.children.forEach(c=>collect(c.result,set))
    }
    return set
  }
  const root=visit(ids(2*x.length).map(i=>({...node([],()=>'g.start '+(i>>1)+' '+!!(i%2)),n:M})),
    rows(x).map(row=>({...row,[row.fixed?'proof':'test']:node([],()=>row.code)})))
  // Place each shared subexpression at the lowest common ancestor of its uses.
  function emit(n,pad,known) {
    let out=''
    function need(d) {
      if(known.has(d)||!d.body) return
      d.deps.forEach(need)
      out+=pad+'have '+d.id+' := '+d.body(d.deps.map(w=>w.id))+'\n'
      known.add(d)
    }
    n.deps.forEach(need)
    if(!n.children) return out+pad+'exact '+n.body(n.deps.map(w=>w.id))+'\n'
    const [a,b]=n.children,L=collect(a.result),R=collect(b.result)
    L.forEach(d=>{if(R.has(d))need(d)})
    out+=pad+'rcases '+n.deps[0].id+' with '+a.proof.id+' | '+b.proof.id+'\n'
    for(const c of n.children) out+=pad+'· '+emit(c.result,pad+'  ',new Set(known)).trimStart()
    return out
  }
  return emit(root,'  ',new Set())
}
const profiles=ids(3**7).map(i=>i.toString(3).padStart(7,'0')).filter(p=>cols(p).length===11)
const name=p=>'col'+p
const target='2121212'
const header=`namespace ProofAtlas500.Heilbronn.Seven
set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384
`
const footer='end ProofAtlas500.Heilbronn.Seven\n'
const pattern=x=>'fun i : Fin 11 => match i.val with '+x.map((v,i)=>'| '+(i===10?'_':i)+' => '+v).join(' ')
const near=z=>'('+z.map((v,i)=>'|y '+i+' - (('+10000*v+' : ℕ) : ℝ)| ≤ 1000').join(' ∧ ')+')'
function profile(p) {
  const x=cols(p)
  return 'def '+name(p)+' : Fin 11 → ℕ := '+pattern(x)+'\n'+
    'theorem cert'+p+' {y : Fin 11 → ℝ} (g : Grid '+name(p)+' y) :\n    '+
    (p===target?near(gold)+' ∨\n    '+near(refl):'False')+' := by\n'+search(x,p===target)
}
function cover() {
  const ns=ids(11)
  let code='theorem locate {x : Fin 11 → ℕ} {y : Fin 11 → ℝ} (g : Grid x y)\n'+
    '    (hx : Monotone x) (hb : x 10 ≤ 6) :\n    x = col2121212 ∧ ('+near(gold)+' ∨\n    '+near(refl)+') := by\n'
  for(let i=0;i<10;i++) code+='  have m'+i+' := hx (show ('+i+' : Fin 11) ≤ '+(i+1)+' by decide)\n'
  for(let i=0;i<9;i++) code+='  have s'+i+' := g.skip hx '+i+' '+(i+1)+' '+(i+2)+' (by decide) (by decide)\n'
  function go(ps,i,pad) {
    if(i===11) {
      const p=ps[0]
      return pad+'have eq : x = '+name(p)+' := by\n'+pad+'  funext j\n'+pad+'  fin_cases j\n'+ns.map(j=>pad+'  · exact h'+j+'\n').join('')+
        pad+'rw [eq] at g\n'+pad+(p===target?'exact ⟨eq, cert'+p+' g⟩':'exact (cert'+p+' g).elim')+'\n'
    }
    const ds=[...new Set(ps.map(p=>cols(p)[i]))]
    let s=pad+'have h'+i+' : '+ds.map(d=>'x '+i+' = '+d).join(' ∨ ')+' := by omega\n'
    if(ds.length===1) return s+go(ps,i+1,pad)
    s+=pad+'rcases h'+i+' with '+ds.map(()=>'h'+i).join(' | ')+'\n'
    for(const d of ds) s+=pad+'· '+go(ps.filter(p=>cols(p)[i]===d),i+1,pad+'  ').trimStart()
    return s
  }
  return code+go(profiles,0,'  ')
}
console.log('import Rules\n'+header)
for (const p of profiles) console.log(profile(p))
console.log(cover()+footer)
