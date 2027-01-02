// Exact finite controls for the parity refinement, not an asymptotic proof.
import assert from 'node:assert/strict';
const primes = [5, 7, 11, 13, 17, 19, 23, 29, 31];
let cases = 0, strict = 0, sharp = 0;
for (let mask = 1; mask < 1 << primes.length; mask++) {
  const P = primes.filter((_, i) => mask >> i & 1);
  const M = Math.max(...P);
  for (let a = 0; a < 16; a++) for (const k of [3*M, 3*M+1, 4*M]) {
    const covered = new Set();
    const C = [[0,0],[0,0],[0,0]];
    for (let x=a+1; x<=a+k; x++) if (P.some(p=>x%p===0)) {
      covered.add(x); C[x%3][x%2]++;
    }
    let same=0, opp=0;
    for (let r=0; r<3; r++) for (let s=r+1; s<3; s++) {
      same += C[r][0]*C[s][0]+C[r][1]*C[s][1];
      opp += C[r][0]*C[s][1]+C[r][1]*C[s][0];
    }
    const E = [new Set(), new Set()];
    const add = (x,y,p) => {
      assert(covered.has(x) && covered.has(y));
      assert.notEqual(x%3,y%3);
      if (x%3>y%3) [x,y]=[y,x];
      const t = x%2===y%2 ? 0 : 1;
      const key = x+':'+y;
      assert(!E[t].has(key)); E[t].add(key);
      assert.equal(Math.abs(x-y),t===0?2*p:p);
    };
    for (const p of P) {
      const x=a+p-a%p;
      add(x,x+2*p,p); add(x,x+p,p); add(x+p,x+2*p,p);
    }
    assert.equal(E[0].size,P.length); assert.equal(E[1].size,2*P.length);
    assert(P.length<=same && 2*P.length<=opp);
    const sq=Math.floor(covered.size**2/9);
    assert(P.length<=sq);
    if (Math.min(same,Math.floor(opp/2))<sq) strict++;
    if (same===P.length && opp===2*P.length) sharp++;
    cases++;
  }
}
assert.equal(cases,24528); assert.equal(strict,23983); assert.equal(sharp,281);
console.log(JSON.stringify({cases,strict,sharp}));
