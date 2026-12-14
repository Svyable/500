// Run with node check_uniform.js beside Uniform.md. Arithmetic only.
const fs = require('node:fs')
const rows = fs.readFileSync(__dirname + '/Uniform.md', 'utf8')
  .split('\n').filter(line => /^\| [012] \|/.test(line))
  .map(line => line.split('|').slice(3, 7).map(Number))

function check(ok) {
  if (!ok) throw Error('Uniform arithmetic check failed')
}
check(rows.length === 24)
const pairs = n => n*(n-1)/2
const triples = n => n*(n-1)*(n-2)/6
let count = 0
for (let s = 14; s <= 300; ++s) {
  const n = 3*s+1, M = 18*s*s-6*s+3, x = s-14
  check(1+n+pairs(n)+triples(n)-triples(n-3) === M-(n-4))
  check(pairs(n-4) > n-4 && pairs(3*s-4) > n-4)
  for (let t = 0; t <= 2; ++t) {
    const r = n-t, R = r-1
    const forced = [0, 2*(1+r+pairs(r)), 4*(1+r)+3*pairs(r)][t]
    const hit = pairs(r)-pairs(r-3)
    const B = M-forced, D = 36*s-25-[0, 2*(3+hit), 12+3*hit][t]
    if (t === 2) check(B === pairs(r)-1)
    const E = [3+2*R+pairs(R), 0, B-pairs(r-3)][t]
    const A = 2*(3*B-E)
    const values = [R,D,A,pairs(R)-pairs(R-14)-D,
      3*A-2*(R+3)*D, 4*A-96*D-2*(R-13)*D,
      (R-2)*(3*A-6*D)-2*R*(R-1)*D,
      (R-2)*(8*A-36*D)-2*R*(R-1)*D-15*D*D]
    values.forEach((v,i) => {
      const [a,b,c,e] = rows[8*t+i]
      check(a>0 && b>=0 && c>=0 && e>=0)
      check(Number.isSafeInteger(v) && v === a+b*x+c*pairs(x)+e*triples(x))
    })
    for (let d = 0; d <= D; ++d) {
      ++count
      if (A > 2*(R+3)*d) continue
      if (3*d >= D && (R-2)*(A-6*d) > R*(R-1)*(D-d)+2*d*(3*d-D)) continue
      check(4*d >= 3*D && A > 32*d+2*(R-13)*(D-d))
    }
  }
}
console.log(count, 'degree profiles excluded')
