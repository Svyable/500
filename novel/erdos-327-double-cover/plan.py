"""Convert a path stream to a Lean term. No trust in the input or this script."""
import sys
from math import prod

def generate(p, k, cutoff):
    primes = [a for a in range(2,p+1) if all(a%i for i in range(2,a))]
    d = prod(primes)
    phi = prod(a-1 for a in primes)
    bs = []
    spans = []
    left, right, since = {}, {}, {}
    for i,line in enumerate(sys.stdin):
        b,side,*path = map(int,line.split())
        bs.append(b)
        f,g = (left,right) if not side else (right,left)
        for x,y in zip(path[::2],path[1::2]):
            if x in f:
                z = f[x]
                del g[z]
                e = (x,z) if not side else (z,x)
                spans.append((since.pop(e),i+1,e))
            f[x],g[y] = y,x
            since[(x,y) if not side else (y,x)] = i+1
    n = len(bs)
    spans.extend((i,n+1,e) for e,i in since.items())
    val = sum(10**10//b for b in bs)
    print(k,n,1-phi*val/(2*d*10**10),file=sys.stderr)
    assert 2*(10**6-cutoff)*(d*10**10) < 10**6*phi*val
    print('import Plan\nnamespace SmoothTransfer\nnamespace Run%d\nopen Plan\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0' % k)
    defs = 0
    def save(t):
        nonlocal defs
        defs += 1
        print(f'noncomputable def a{defs} : Plan := {t}')
        return f'a{defs}'
    def build(lo,hi,rows):
        common = []
        mid = (lo+hi)//2
        l,r = [],[]
        for start,end,e in rows:
            if start <= lo and hi <= end:
                common.append(e)
            else:
                if start < mid: l.append((start,end,e))
                if end > mid: r.append((start,end,e))
        if hi == lo+1:
            t = 'done'
        else:
            a = build(lo,mid,l)
            b = build(mid,hi,r)
            t = f'(cut {bs[mid-1]} {a} {b})'
        for x,y in common:
            if len(t)>800: t=save(t)
            t = f'(put {x} {y} {t})'
        return save(t) if len(t)>400 else t
    def split(lo,hi,depth):
        if depth == 0:
            t = save(build(lo,hi,[row for row in spans if row[0]<hi and row[1]>lo]))
            proof = "by decide +kernel"
        else:
            mid=(lo+hi)//2
            l = split(lo,mid,depth-1)
            r = split(mid,hi,depth-1)
            t=save(f'(cut {bs[mid-1]} {l} {r})')
            proof = f'combine (by decide) ok{l} (by decide +kernel) ok{r}'
        print(f'theorem ok{t} : check {k} {d} {t} {bs[lo-1] if lo else 1} 0 0 0 {lo} = true := {proof}')
        return t
    t = split(0,n+1,3)
    print(f'theorem checked : check {k} {d} {t} 1 0 0 0 0 = true := ok{t}')
    print(f'theorem value : score {t} = {val} := by decide +kernel')
    print('#print axioms checked')
    m = 1
    print('theorem phi1 : Nat.totient 1 = 1 := Nat.totient_one')
    for q in primes:
        print(f'theorem phi{m*q} : Nat.totient {m*q} = {prod(j-1 for j in primes if j<=q)} := by')
        print(f'  rw [show {m*q} = {m} * {q} by rfl, Nat.totient_mul (m := {m}) (n := {q}) (by decide), phi{m}, Nat.totient_prime (p := {q}) (by decide)]')

        m *= q
    print(f"""theorem density :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ {k}*x*y) →
      1000000 * A.card < {cutoff} * N := by
  apply Plan.bound checked (by decide) {cutoff} (by decide)
  rw [phi{d}, value]
  decide
#print axioms density
end Run{k}
end SmoothTransfer""")

generate(*map(int,sys.argv[1:]))

