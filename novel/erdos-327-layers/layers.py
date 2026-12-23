"""Produce a common suffix and independent prime prefixes. All output is untrusted."""
from math import prod
from contextlib import redirect_stdout
from itertools import islice
from subprocess import run, DEVNULL

primes = [a for a in range(2,500) if all(a%i for i in range(2,a))]
d = prod(x for x in primes if x<=89)
phi = prod(x-1 for x in primes if x<=89)
factors = [x for x in primes if x>89]
rank = 700
scale = 10**10

def parse(lines):
    bs, spans, active, vertices = [], [], {}, set()
    for i, line in enumerate(lines,1):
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
    return bs, spans, vertices

def slots_for(vertices):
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
    return offsets, slots

def generate(k, bs, spans, slots, offsets):
    prefix = [0]
    for b in bs:
        prefix.append(prefix[-1] + 10**10//b)
    n = len(bs)
    name = 'Suffix' if k == 1 and n > rank else f'Head{k}'
    header = f'namespace SmoothTransfer.{name}\nopen Pack LayerSlot\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0'
    footer = f'end SmoothTransfer.{name}'
    def start(modules):
        for mod in modules:
            print('import '+mod)
        print(header)
    if name == 'Suffix':
        with open('LayerSlot.lean','w') as out, redirect_stdout(out):
            print('import Bridge\nnamespace SmoothTransfer.LayerSlot')
            print(f'def table : Nat := 0x{offsets:x}')
            print('def slot (x : Nat) := x / 4096 + ((table >>> (20 * (x % 4096))) % 1048576)')
            print('end SmoothTransfer.LayerSlot')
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
                start(['LayerSlot'])
                t=save(visit(lo,hi,rows,u,paid,node,0))
                print(f'theorem t{node} : {ticket} :=')
                print(f'  ⟨{t}, by decide +kernel, by decide +kernel, by decide +kernel⟩')
                print(footer)
            return
        # Short chains cap peak kernel memory, even at the largest handoffs.
        startParts, startJoins = len(parts), len(joins)
        v,m=u,paid
        chunks = []
        for off in range(0,len(common),640):
            before, count = v,m
            chunk = common[off:off+640]
            for xs in chunk:
                for x in xs:
                    bit = 1 << slots[x]
                    assert not v & bit
                    v |= bit
                m += len(xs)-1
            key = f'{node:03}_{off}'
            mod = f'{name}Carry{key}'
            parts.append(mod)
            with open(mod+'.lean','w') as out, redirect_stdout(out):
                start(['LayerSlot'])
                t = 'Chain.stop'
                for xs in reversed(chunk):
                    if len(t)>780: t=save(t,'Chain')
                    t=f'(Chain.add {xs} {t})'
                t=save(t,'Chain')
                print(f'theorem w{key} : walk slot {k} {d} {low} {t} 0x{before:x} {count} = some (0x{v:x},{m}) := by decide +kernel')
                print(footer)
            chunks.append((t,key))
        visit(lo,mid,l,v,m,node*2,depth-1)
        visit(mid,hi,r,v,m,node*2+1,depth-1)
        proof = f'joinTicket (by decide) t{node*2} t{node*2+1}'
        for t,key in reversed(chunks):
            proof=f'extendTicket {t} w{key} ({proof})'
        joins.append(f'theorem t{node} : {ticket} :=\n  {proof}')
        if name == 'Suffix' and 32 <= node < 64:
            mod = f'Section{node}'
            with open(mod+'.lean','w') as out, redirect_stdout(out):
                start(parts[startParts:])
                print(*joins[startJoins:],sep='\n')
                print(footer)
            parts[startParts:] = [mod]
            del joins[startJoins:]
    lo = rank+1 if name == 'Suffix' else 0
    visit(lo,n+1,[(a,b,xs) for a,b,xs in spans if b>lo],0,0,1,11 if lo else 4)
    with open(name+'Root.lean','w') as out, redirect_stdout(out):
        start(parts)
        print(*joins,sep='\n')
        print('#print axioms t1')
        print(footer)
    return prefix[-1]-prefix[lo]

def main():
    with open('stream') as stream:
        bs, spans, vertices = parse(stream)
    assert len(bs)==75289 and bs[rank]==3045
    offsets, slots = slots_for(vertices | set(range(1,3046)))
    suffix = generate(1,bs,spans,slots,offsets) + scale//bs[rank]
    scores = {}
    for k in factors+[1]:
        if k==1:
            with open('stream') as stream:
                inp = list(islice(stream,rank))
        else:
            inp = run(['./search','89',str(k),'12000','32'],stdout=-1,
                      stderr=DEVNULL,check=True).stdout.splitlines()[:rank]
        bs0, rows, vs = parse(inp)
        assert len(bs0)==rank and vs <= slots.keys()
        scores[k] = generate(k,bs0,rows,slots,offsets)+suffix
    H, tot, gain = d, phi, 0
    for k in factors+[1]:
        gain += (scores[k]*tot*10**6)//(H*k)
        if k>1:
            H *= k
            tot *= k-1
    print('ceiling',1-gain/10**16)
    assert gain > 270253*10**10
    release(scores)

def release(scores):
    with open('First.lean','w') as out, redirect_stdout(out):
        for k in factors+[1]:
            print(f'import Head{k}Root')
        print('import SuffixRoot\nimport Layers\nnamespace SmoothTransfer.First')
        print('open Pack LayerSlot\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0')
        h = tot = 1
        print('theorem phi1 : Nat.totient 1 = 1 := Nat.totient_one')
        for k in primes:
            tot *= k-1
            print(f'theorem phi{h*k} : Nat.totient {h*k} = {tot} := by')
            print(f'  rw [show {h*k} = {h} * {k} by rfl, Nat.totient_mul (m := {h}) (n := {k}) (by decide), phi{h}, Nat.totient_prime (p := {k}) (by decide)]')
            h *= k
        H, tot, branches = d, phi, []
        for k in factors+[1]:
            v = scores[k]*tot*10**6//(H*k)
            branches.append((H,k,v))
            print(f'theorem e{k} : Earn {d} {H} {k} {v} := by')
            print(f'  apply earn (joinTicket (by decide) Head{k}.t1 (liftTicket Suffix.t1)) (by decide) (by decide)')
            print(f'  rw [phi{H}]')
            print('  decide')
            H *= k
            tot *= k-1
        name, val = 'e1', branches[-1][2]
        for H,k,v in reversed(branches[:-1]):
            val += v
            print(f'theorem b{k} : Earn {d} {H} 1 {val} :=')
            print(f'  splitEarn (by decide) (by decide) e{k} {name}')
            name = f'b{k}'
        print(f"""theorem density :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ x*y) →
      1000000 * A.card < 729747 * N :=
  finish {name} (by decide)
#print axioms density
end SmoothTransfer.First""")

if __name__=='__main__':
    main()
