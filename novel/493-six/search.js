// All values below are integers below 2^53 until the final division.
// The two sweeps test all choices of the indicated masks in the given
// subfamilies. Nothing assumes that an extremizer has this structure.
const compile=require("./seven.js");
function solver(n){
  let denominator=n;
  for(let i=1;i<=n;i++)denominator*=i*i;
  return ([g])=>{
    const {nodes,root}=compile(g);
    const total=nodes[root].score;
    return [total,denominator,total/denominator];
  };
}
const cases = [
  [[1,3,5,10,31,63],2536938],
  [[1,3,5,10,23,45,127],144553751],
  [[1,3,5,10,22,41,127,255],10583247000]
];
for (const [g,expect] of cases) {
  if (!g.every((x,i)=>x&(1<<i))) throw Error("diagonal");
  const r = solver(g.length)([g]);
  console.log(g,r);
  if (r[0]!==expect) throw Error("score");
}
if(process.argv.includes("--sweep")){
  for(const n of [7,8]){
    const solve=solver(n);
    let best=1;
    function test(g){
      const r=solve([g]);
      if(r[2]<best){best=r[2]; console.log(g,r)}
    }
    if(n===7){
      for(let i=16;i<32;i++) for(let j=32;j<64;j++) test([1,3,5,10,i,j,127]);
    }else{
      for(const [i,j] of [[23,45],[22,41],[21,42],[21,63]])
        for(let k=64;k<128;k++) test([1,3,5,10,i,j,k,255]);
    }
  }
}