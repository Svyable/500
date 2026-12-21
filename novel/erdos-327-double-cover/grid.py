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
    # Assign a slot by translating each residue class. Only equality
    # preservation is required: collisions lead to rejection by Pack.good.
    bins = [[] for _ in range(4096)]
    for x in vertices:
        bins[x % 4096].append(x // 4096)
    used, offsets = 0, 0
    slots = {}
    for j in sorted(range(len(bins)), key=lambda j: -len(bins[j])):
        forbidden = 0
        for x in bins[j]:
            forbidden |= used >> x
        a = ((forbidden+1) & ~forbidden).bit_length()-1
        assert a < 2**20
        offsets |= a << (20*j)
        for x in bins[j]:
            used |= 1 << (a+x)
            slots[x*4096+j] = a+x
    prefix = [0]
    for b in bs:
        prefix.append(prefix[-1] + 10**10//b)
    val = prefix[-1]
    assert (n,val) == {1:(23006,21192757390), 2:(23968,22299260299)}[k]
    print(k,n,val,1-phi*val/(d*10**10),file=sys.stderr)
    assert (10**6-cutoff)*(d*10**10) < 10**6*phi*val
    name = f'Grid{k}'
    header = f'namespace SmoothTransfer.Grid{k}\nopen Pack\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0'
    footer = f'end SmoothTransfer.Grid{k}'
    def start(modules):
        for mod in modules:
            print('import '+mod)
        print(header)
    with open(name+'Slot.lean','w') as out, redirect_stdout(out):
        start(['Bridge'])
        print(f'def table : Nat := 0x{offsets:x}')
        print('def slot (x : Nat) := x / 4096 + ((table >>> (20 * (x % 4096))) % 1048576)')
        print(footer)
    defs = 0
    def save(t,ty='Pack'):
        nonlocal defs
        defs += 1
        print(f'noncomputable def a{defs} : {ty} := {t}')
        return f'a{defs}'
    joins = []
    parts = []
    def visit(lo,hi,rows,u,paid,node,depth):
        mid = (lo+hi)//2
        common,l,r = [],[],[]
        for i,j,e in rows:
            if i <= lo and hi <= j:
                common.append(e)
            else:
                if i < mid: l.append((i,j,e))
                if mid < j: r.append((i,j,e))
        low = bs[lo-1] if lo else 1
        if depth <= 0:
            if hi == lo+1:
                t = 'done'
            else:
                a = visit(lo,mid,l,0,0,0,depth-1)
                b = visit(mid,hi,r,0,0,0,depth-1)
                t = f'(cut {bs[mid-1]} {a} {b})'
            for xs in common:
                if len(t)>780: t=save(t)
                t=f'(put {xs} {t})'
            return save(t) if len(t)>400 else t
        ticket = f'Ticket slot {k} {d} {low} 0x{u:x} {paid} {lo} {hi-lo-1} {prefix[hi-1]-prefix[lo]}'
        if depth == 1:
            mod = f'{name}Part{node:03}'
            parts.append(mod)
            with open(mod+'.lean','w') as out, redirect_stdout(out):
                start([name+'Slot'])
                t=save(visit(lo,hi,rows,u,paid,node,0))
                print(f'theorem t{node} : {ticket} :=')
                print(f'  ⟨{t}, by decide +kernel, by decide +kernel, by decide +kernel⟩')
                print(footer)
            return
        v,m=u,paid
        for xs in common:
            for x in xs:
                bit = 1 << slots[x]
                assert not v & bit
                v |= bit
            m += len(xs)-1
        visit(lo,mid,l,v,m,node*2,depth-1)
        visit(mid,hi,r,v,m,node*2+1,depth-1)
        proof = f'joinTicket (by decide) t{node*2} t{node*2+1}'
        if common:
            mod=f'{name}Carry{node:03}'
            parts.append(mod)
            with open(mod+'.lean','w') as out, redirect_stdout(out):
                start([name+'Slot'])
                t = 'Chain.stop'
                for xs in reversed(common):
                    if len(t)>780: t=save(t,'Chain')
                    t=f'(Chain.add {xs} {t})'
                t=save(t,'Chain')
                print(f'theorem w{node} : walk slot {k} {d} {low} {t} 0x{u:x} {paid} = some (0x{v:x},{m}) := by decide +kernel')
                print(footer)
            proof=f'extendTicket {t} w{node} ({proof})'
        joins.append(f'theorem t{node} : {ticket} :=\n  {proof}')
    visit(0,n+1,spans,0,0,1,8)
    with open(name+'Root.lean','w') as out, redirect_stdout(out):
        start(parts)
        print(*joins,sep='\n')
        print('#print axioms t1')
        print(footer)
    start([name+'Root','Shared'])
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
  apply Pack.releaseBound t1 (by decide) {cutoff} (by decide)
  rw [phi{d}]
  decide
#print axioms density
end SmoothTransfer.Grid{k}""")

generate(*map(int,sys.argv[1:]))



