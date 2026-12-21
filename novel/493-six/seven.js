// Generate the labeled decision tree using a different coordinate system
// for each suffix. The permutation moves the observed part of each old
// incidence class first. It acts on both the next mask and used labels.
function compile(g){
  const n=g.length, size=1<<n, bits=g.map((_,i)=>1<<i);
  if(!g.every((x,i)=>x&bits[i])) throw Error("no diagonal");
  const fact=[1];
  for(let i=1;i<=n;i++) fact.push(i*fact[i-1]);
  const mem=new Map(), interned=new Map(), nodes=[];
  function make(op,data,score){
    const key=op+":"+data.join(",");
    if(interned.has(key)) return interned.get(key);
    const id=nodes.length;
    nodes.push({op,data,score});
    interned.set(key,id);
    return id;
  }
  const stop=make("stop",[],0);
  const empty=Array(size).fill(stop);
  const maps=new Map();
  function split(cells,x){
    const key=cells.join(",")+":"+x;
    if(maps.has(key)) return maps.get(key);
    let pos=0, y=0, order=[], next=[], mult=1;
    for(const c of cells){
      for(const d of [c&x,c&~x]){
        if(!d) continue;
        const a=bits.filter(b=>b&d);
        const block=((1<<a.length)-1)<<pos;
        if(d&x)y|=block;
        next.push(block);
        order.push(...a);
        pos+=a.length;
        mult*=fact[a.length];
      }
    }
    const p=Array.from({length:size},(_,i)=>
      order.reduce((s,b,j)=>s|((i&b)?1<<j:0),0));
    const result={p,y,next,mult};
    maps.set(key,result);
    return result;
  }
  function build(cells,pool){
    const k=pool[0].length;
    if(k===0)return empty;
    const key=cells.join(",")+":"+pool.join(";");
    if(mem.has(key))return mem.get(key);
    const groups=new Map();
    for(const rows of pool){
      rows.forEach((x,i)=>{
        const {p,y}=split(cells,x);
        if(!groups.has(y))groups.set(y,[]);
        groups.get(y).push(rows.filter((_,j)=>i!==j).map(r=>p[r]).sort((a,b)=>a-b));
      });
    }
    const branches=Array.from({length:size},()=>[]);
    for(let x=1;x<size;x++){
      const {p,y,next,mult}=split(cells,x);
      if(!groups.has(y))continue;
      const h=groups.get(y);
      const child=build(next,h);
      const mass=h.length*fact[k-1]*mult;
      for(let u=0;u<size;u++){
        const skip=child[p[u]], moves=[];
        let best=nodes[skip].score;
        for(let v=x&~u;v;v&=v-1){
          const t=child[p[u|(v&-v)]];
          moves.push(t);
          best=Math.max(best,mass+nodes[t].score);
        }
        moves.sort((a,b)=>a-b);
        branches[u].push(make("act",[mass,skip,...moves],best));
      }
    }
    const out=branches.map(row=>make("see",row.sort((a,b)=>a-b),
       row.reduce((s,j)=>s+nodes[j].score,0)));
    mem.set(key,out);
    return out;
  }
  const root=build([size-1],[g])[0];
  const live=new Set();
  function visit(i){
    if(live.has(i))return;
    live.add(i);
    const {op,data}=nodes[i];
    data.slice(op==="act"?1:0).forEach(visit);
  }
  visit(root);
  return {nodes,root,live};
}
function emit(g){
  const {nodes,root,live}=compile(g);
  console.log("import Game\nnamespace Atlas493.Seven\nset_option maxRecDepth 10000");
  nodes.forEach(({op,data,score},i)=>{
    if(!live.has(i))return;
    let rhs="Checked.stop";
    if(op==="act"){
      const [mass,skip,...moves]=data;
      rhs="g"+skip;
      for(const j of moves)rhs="Checked.best (Checked.earn "+mass+" g"+j+") ("+rhs+")";
    }else if(op==="see"){
      const count=new Map();
      for(const j of data)count.set(j,1+(count.get(j)||0));
      for(const [j,m] of count)rhs="Checked.plus (Checked.copies "+m+" g"+j+") ("+rhs+")";
    }
    console.log("def g"+i+" : Checked "+score+" := "+rhs);
  });
  console.log("def seven : Game := g"+root+".game");
  console.log("theorem seven_value : value seven = 144553751 := g"+root+".exactValue");
  console.log(`
theorem seven_bound {s : Nat} (h : Attains seven s) :
    177811200 * s ≤ 144553751 * (7 * 5040 * 5040) := by
  have hs := sound h
  rw [seven_value] at hs
  exact Nat.le_trans (Nat.mul_le_mul_left 177811200 hs) (by decide)

theorem stronger : 144553751 * 172800 < 140941 * 177811200 := by decide

#print axioms seven_bound
#print axioms seven_value
end Atlas493.Seven`);
}
if(require.main===module){
  const c=compile([1,3,5,10,31,63]);
  if(c.nodes[c.root].score!==2536938)throw Error("six control");
  emit([1,3,5,10,23,45,127]);
}
module.exports=compile;
