"""Convert disjoint clique updates to a Lean term. No trust in the input or this script."""
import sys
from math import prod
from contextlib import redirect_stdout

def generate(p, k, cutoff):
    primes = [a for a in range(2,p+1) if all(a%i for i in range(2,a))]
    d = prod(primes)
    phi = prod(a-1 for a in primes)
    bs = []
    spans = []
    active = {}
    vertices = set()
    for i, line in enumerate(sys.stdin,1):
        b, *nums = map(int,line.split())
        bs.append(b)
        while nums:
            assert nums[0] == 0
            h = nums[1]
            nums = nums[2:]
            j = nums.index(0) if 0 in nums else len(nums)
            group, nums = nums[:j], nums[j:]
            vertices.update(group)
            if h in active:
                start, xs = active[h]
                spans.append((start,i,xs))
            active[h] = (i,group)
    n = len(bs)
    spans.extend((start,n+1,xs) for start,xs in active.values())
    # Displace buckets into a short mask. Collisions fail the Lean test.
    bins = [[] for _ in range(1024)]
    for x in vertices:
        bins[x%1024].append(x//1024)
    used = set()
    offsets = 0
    for j in sorted(range(1024),key=lambda j:-len(bins[j])):
        if not bins[j]: continue
        a = 0
        while any(x+a in used for x in bins[j]): a += 1
        assert a < 65536
        offsets |= a << (16*j)
        used.update(x+a for x in bins[j])
    val = sum(10**10//b for b in bs)
    print(k,n,1-phi*val/(d*10**10),file=sys.stderr)
    assert (10**6-cutoff)*(d*10**10) < 10**6*phi*val
    name = 'C327Single' if k == 1 else 'C327Double'
    shards = []
    header = f'namespace SmoothTransfer\nnamespace Clique{k}\nopen Pack\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0'
    footer = f'end Clique{k}\nend SmoothTransfer'
    with open(name+'Slot.lean','w') as out, redirect_stdout(out):
        print('import Pack')
        print(header)
        print(f'def table : Nat := 0x{offsets:x}')
        print('def slot (x : Nat) := x / 1024 + ((table >>> (16 * (x % 1024))) % 65536)')
        print(footer)
    defs = 0
    def save(t):
        nonlocal defs
        defs += 1
        print(f'noncomputable def a{defs} : Pack := {t}')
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
        for xs in common:
            if len(t)>800: t=save(t)
            t = f'(put {xs} {t})'
        return save(t) if len(t)>400 else t
    def split(lo, hi, depth):
        mid = (lo+hi)//2
        low = bs[lo-1] if lo else 1
        if depth == 0:
            mod = f'{name}Part{len(shards):02}'
            shards.append(mod)
            with open(mod+'.lean','w') as out, redirect_stdout(out):
                print('import '+name+'Slot')
                print(header)
                t = save(build(lo,hi,[row for row in spans if row[0]<hi and row[1]>lo]))
                print(f'theorem ok{t} : check slot {k} {d} {t} {low} 0 0 {lo} = true := by decide +kernel')
                print(f'theorem len{t} : size {t} = {hi-lo-1} := by decide +kernel')
                w = sum(10**10//b for b in bs[lo:hi-1])
                print(f'theorem pts{t} : score {t} = {w} := by decide +kernel')
                print(footer)
            return t
        l = split(lo, mid, depth-1)
        r = split(mid, hi, depth-1)
        t = save(f'(cut {bs[mid-1]} {l} {r})')
        print(f'theorem ok{t} : check slot {k} {d} {t} {low} 0 0 {lo} = true :=')
        print(f'  combine (by decide) ok{l} (by rw [len{l}]) ok{r}')
        print(f'theorem len{t} : size {t} = {hi-lo-1} := by rw [{t}, size, len{l}, len{r}]')
        w = sum(10**10//b for b in bs[lo:hi-1])
        print(f'theorem pts{t} : score {t} = {w} := by rw [{t}, score, pts{l}, pts{r}]')
        return t

    depth = 4
    assert n+1 >= 2**depth
    for j in range(2**depth):
        print(f'import {name}Part{j:02}')
    print(header)
    t = split(0,n+1,depth)
    print(f'theorem checked : check slot {k} {d} {t} 1 0 0 0 = true := ok{t}')
    print(f'theorem value : score {t} = {val} := pts{t}')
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
  apply Pack.bound checked (by decide) {cutoff} (by decide)
  rw [phi{d}, value]
  decide
#print axioms density
end Clique{k}
end SmoothTransfer""")

generate(*map(int,sys.argv[1:]))


