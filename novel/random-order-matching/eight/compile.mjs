// node compile.mjs > Table.lean
const masks = Array.from({length:256},(_,i)=>i);
const pop = masks.map(i=>i.toString(2).split('1').length-1);
const factorial = [1,1,2,6,24,120,720,5040,40320];
const layers = factorial.map(()=>new Map());
const emitFlow = process.argv.includes('--quotient-flow');
const emitSubtree = process.argv.includes('--subtree-fixture');
if(emitFlow&&emitSubtree)throw Error('choose just one export');
const flowReceipts = new Map();
const bits = masks.filter(i=>pop[i]===1);
function canonical(rows) {
  const order = rows.slice().sort((a,b)=>pop[a]-pop[b]);
  let key, rename, aut = 0;
  function visit(k) {
    if (k < rows.length) {
      for(let j=k;j<rows.length && pop[order[j]]===pop[order[k]];j++) {
        [order[k],order[j]]=[order[j],order[k]];
        visit(k+1);
        [order[k],order[j]]=[order[j],order[k]];
      }
      return;
    }
    const columns = bits.map((b,i)=>order.reduce((v,r)=>2*v+Number(!!(b&r)),0)*8+i).sort((a,b)=>a-b);
    const s = String.fromCharCode(...columns.map(v=>v>>3));
    if (key!==undefined && s>key) return;
    if (s!==key) {
      key=s; aut=0; rename=[];
      columns.forEach((v,i)=>rename[1<<(v&7)]=1<<i);
    }
    let f=1;
    for(let i=0,j=1;i<7;i++) {
      if ((columns[i]>>3)===(columns[i+1]>>3)) f*=++j;
      else j=1;
    }
    aut+=f;
  }
  visit(0);
  return {key,rename,aut};
}
for(const [w,x,y] of [[1569,22,41],[1280,19,44],[640,21,42],[144,19,48],[144,19,36]]) {
  const graph=[1,3,5,10,x,y,127,255];
  if (!graph.every((r,i)=>r&(1<<i)) || new Set(graph).size!==8) throw Error('diagonal');
  for(const m of masks) {
    const rows=graph.filter((r,i)=>m&(1<<i));
    const {key,aut,rename}=canonical(rows);
    const layer=layers[rows.length];
    if(!layer.has(key))layer.set(key,{rows:rows.map(r=>bits.reduce((v,b)=>r&b?v|rename[b]:v,0)),mass:0});
    layer.get(key).mass+=w*aut*factorial[8-rows.length];
  }
}
const table=[], seen=new Map(), scores=[];
function intern(tag,items,score){
  const key=tag+items.join(',');
  if(!seen.has(key)){
    seen.set(key,table.length);table.push([tag,items]);scores.push(score);
  }
  return seen.get(key);
}
intern('z',[],0);
for(let depth=8;depth>=0;depth--)for(const state of layers[depth].values()){
  const {rows,mass}=state;
  if(depth===8){state.ids=masks.map(()=>0);continue;}
  const branches=masks.map(()=>[]);
  let total=0;
  const flowEdges=[];
  if(emitFlow)flowReceipts.set(state,flowEdges);
  for(const x of masks){
    if(![1,2,3,7,8].includes(pop[x])||rows.includes(x))continue;
    const {key,rename}=canonical([...rows,x]);
    const child=layers[depth+1].get(key);
    if(!child)continue;
    total+=child.mass;
    if(emitFlow)flowEdges.push([x,child]);
    const perm=[0];
    for(let m=1;m<256;m++)perm[m]=perm[m&(m-1)]|rename[m&-m];
    for(const u of masks){
      const skip=child.ids[perm[u]],moves=[];
      let score=scores[skip];
      for(let l=x&~u;l;l&=l-1){
        const j=child.ids[perm[u|(l&-l)]];
        moves.push(j);score=Math.max(score,child.mass+scores[j]);
      }
      moves.sort((a,b)=>a-b);
      branches[u].push(intern('a',[child.mass,skip,...moves],score));
    }
  }
  if(total!==mass)throw Error('partition');
  state.ids=branches.map(row=>{
    const items=[];let score=0;
    for(const i of row.sort((a,b)=>a-b)){
      score+=scores[i];
      if(items.at(-2)===i)items[items.length-1]++;
      else items.push(i,1);
    }
    return intern('s',items,score);
  });
}
const root=[...layers[0].values()][0],live=new Set();
function mark(i){
  if(live.has(i))return;
  live.add(i);
  const [tag,data]=table[i];
  if(tag==='a')data.slice(1).forEach(mark);
  if(tag==='s')for(let j=0;j<data.length;j+=2)mark(data[j]);
}
const fixture = emitSubtree ? [...layers[7].values()].find(s=>s.rows.join(',')==='128,192,160,80,104,148,255') : undefined;
if(emitSubtree&&!fixture)throw Error('missing known depth-seven fixture');
const endpoint=emitSubtree ? fixture.ids[254] : root.ids[0];
mark(endpoint);
const ids=[...live].sort((a,b)=>a-b);
const score=scores[endpoint];
const ref=new Map(ids.map((id,i)=>[id,i]));
const data=ids.map(i=>{
  const [tag,d]=table[i];
  if(tag==='z')return '0';
  if(tag==='a')return [1,d[0],...d.slice(1).map(j=>ref.get(j))].join(' ');
  return [2,...d.map((j,k)=>k%2?j:ref.get(j))].join(' ');
}).join('\n');
const source='import Game\nnamespace Matching\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\nnoncomputable def cert : Cert '+score+' := readGame "\n'+data+'\n"\nend Matching\n';
if(emitSubtree)process.stdout.write('import Game\nnamespace MatchingBridge\nopen Matching\nnoncomputable def actualSubtree : Cert '+score+' := readGame "\n'+data+'\n"\nend MatchingBridge\n');
else if(!emitFlow)process.stdout.write(source);
else {
  const shapes = layers.map(layer=>[...layer.values()]);
  const indices = shapes.map(layer=>new Map(layer.map((state,id)=>[state,id])));
  const last = shapes.length - 1;
  const out = ['import FlowLedger','open MatchingBridge','set_option maxHeartbeats 0','set_option maxRecDepth 32768'];
  for(let d=0;d<last;d++){
    const rows=shapes[d].map(state=>{
      const es=flowReceipts.get(state).map(([x,c])=>'('+x+','+indices[d+1].get(c)+')');
      return '⟨'+state.mass+',['+es+']⟩';
    });
    out.push('def layer'+d+' : List FlowRow := [\n'+rows.join(',\n')+'\n]');
  }
  const terminal=shapes[last].map(s=>'('+s.mass+',['+s.rows+'])');
  out.push('theorem exactTerminalRows : terminalRows = ['+terminal+'] := rfl');
  for(let d=0;d<last;d++){
    const next = d+1===last ? '(terminalRows.map Prod.fst)' : '(layer'+(d+1)+'.map FlowRow.mass)';
    out.push('theorem checkedLayer'+d+' : (∀ r ∈ layer'+d+', r.Valid '+next+') := by decide');
  }
  const ds=Array.from({length:last},(_,i)=>i);
  out.push('theorem verifiedFlow : FlowOK ['+ds.map(i=>'layer'+i)+'] (terminalRows.map Prod.fst) :=\n  ⟨'+ds.map(i=>'checkedLayer'+i)+', trivial⟩');
  out.push('theorem rootCount : layer0.map FlowRow.mass = [weight worlds] := by rw [worlds_weight]; rfl');
  for (const n of ['exactTerminalRows','verifiedFlow','rootCount']) out.push('#print axioms '+n);
  process.stdout.write(out.join('\n')+'\n');
}
