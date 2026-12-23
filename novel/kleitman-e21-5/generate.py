"""Generate untrusted finite witness data. All proofs are checked by the kernel."""
from trace import rows,run,owner
data=[list(map(int,l.split())) for l in open('21.txt')]
table={z:i+1 for z,i in owner.items()}
table[0]=0
for x in [1,3,25,120]:
    for z,b in run(x):
        table.setdefault(z,8191)
buckets=[[] for _ in range(4093)]
for z in table:buckets[z%4093].append(z)
offset=[0]*4093
slots=[None]*16384
for i in sorted(range(4093),key=lambda i:-len(buckets[i])):
    for d in range(16384):
        if all(slots[(z+d)%16384] is None for z in buckets[i]):break
    else:raise ValueError()
    offset[i]=d
    for z in buckets[i]:slots[(z+d)%16384]=table[z]
slots=[8191 if x is None else x for x in slots]
def lookup(z):return slots[(z+offset[z%4093])%16384]
assert all(lookup(z)==v for z,v in table.items())
def nat(seq,bits):return hex(sum(x<<(bits*i) for i,x in enumerate(seq)))
header='set_option maxRecDepth 50000\nset_option maxHeartbeats 0\nnamespace K21\n'
with open('Labels.lean','w') as f:
    print('import Packing\n'+header,file=f)
    for name,values in [('offset',offset),('labels',slots)]:
        print('def '+name+' (x : Nat) : Nat :=\n  let t := match x / 512 with',file=f)
        for i in range(0,len(values),512):print('    |',i//512,'=>',nat(values[i:i+512],14),file=f)
        print('    | _ => 0\n  (t >>> (14 * (x % 512))) &&& 16383',file=f)
    print('''def label (x : Nat) := labels ((x + offset (x % 4093)) % 16384)
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, u => (u &&& 2097151) :: unpack k (u >>> 21)
def path (p : Nat) : Path :=
  ⟨p &&& 2097151, (p >>> 21) &&& 2097151, unpack ((p >>> 42) &&& 7) (p >>> 45)⟩
def mk (a b c d e : Nat) : Row := ⟨path a, path b, path c, path d, path e⟩
end K21''',file=f)
def bits(x):return [i for i in range(21) if x>>i&1]
def moves(x,y):
    seq=[]
    for a,b in zip(bits(x&~y),bits(y&~x)):
        assert a>b
        x^=(1<<a)|(1<<b)
        seq.append(x)
    assert x==y
    return seq[:-1]
def row(v):
    x,c,*ys=v
    src=[x]*c+ys
    dst=[0]*5
    for t,(_,j) in enumerate(sorted((k,j) for j,z in enumerate(src) for k in bits(z))):
        dst[j]|=1<<t
    codes=[]
    for a,b in zip(src,dst):
        p=moves(a,b)
        codes.append(hex(a+(b<<21)+(len(p)<<42)+(int(nat(p,21),16)<<45)))
    return 'mk '+' '.join(codes)
step=96
for i in range(0,len(data),step):
    chunk=data[i:i+step]
    with open('Block%d.lean'%(i//step),'w') as f:
        print('import Labels\n'+header,file=f)
        print('def block%d : List Row := ['%i+',\n'.join(map(row,chunk))+']',file=f)
        print(f'''theorem checked{i} : check label {i+1} block{i} = true := by decide +kernel
theorem covers{i} {{F : List Nat}} (sh : Shifted F) (no : No5 F) :
    ∀ j, {i+1} ≤ j → j < {i+len(chunk)+1} → Covers label F j :=
  check_sound sh no block{i} {i+1} checked{i}
end K21''',file=f)
def small(v):
    x=v[0]; y=[0,1,3,25,120][x.bit_count()]
    p=moves(x,y)
    return 'path '+hex(x+(y<<21)+(len(p)<<42)+(int(nat(p,21),16)<<45))
starts=list(range(0,len(data),step))
for i in starts:
    chunk=data[i:i+step]
    with open('Block%d.lean'%(i//step),'a') as f:
        print('namespace K21\ndef thin%d : List Path := ['%i+',\n'.join(map(small,chunk))+']',file=f)
        print(f'''theorem small{i} {{F : List Nat}} (sh : Shifted F) (ban : Banned F) :
    ∀ j, {i+1} ≤ j → j < {i+len(chunk)+1} → Small label F j :=
  thin_sound sh ban thin{i} {i+1} (by decide +kernel)
end K21''',file=f)
with open('Trace.lean','w') as f:
    print('import Labels\n'+header,file=f)
    for x in [1,3,25,120]:
        print(f'''theorem exclude{x} {{F : List Nat}} (sh : Shifted F) (no : No5 F)
    (ex : Exact label F) (hx : {x} ∈ F) : False := by''',file=f)
        d=run(x)
        for (z,b),deps in d.items():
            name=f'h{z}_{b}'
            print(f'  have {name} : {z} '+('∈' if b else '∉')+' F := by',file=f)
            if z==x and not deps:
                rhs='exact hx'
            elif not deps:
                rhs=f'apply Classical.byContradiction; intro h; exact (by decide +kernel : ¬ label {z} < 4567) (ex.1 {z} ⟨by decide,h⟩)'
            elif b and deps[0][1]:
                t=deps[0][0]
                rhs=f'exact chainB_mem (a := {t}) (p := []) (by decide +kernel) sh h{t}_1'
            elif b:
                t=deps[0][0]
                rhs=f'apply Classical.byContradiction; intro h; exact (by decide : {z} ≠ {t}) (ex.2 {z} {t} ⟨by decide,h⟩ ⟨by decide,h{t}_0⟩ (by decide +kernel))'
            elif not deps[0][1]:
                t=deps[0][0]
                rhs=f'intro h; exact h{t}_0 (chainB_mem (a := {z}) (p := []) (by decide +kernel) sh h)'
            else:
                v=data[owner[z]];a,c,*ys=v
                rhs='intro h; exact forbid sh no ('+row(v)+') (by decide +kernel) '+' '.join('h' if t==z else f'h{t}_1' for t in [a]*c+ys)
            print('    '+rhs,file=f)
        print(f'  exact h{z}_0 h{z}_1',file=f)
    print('''theorem banned {F : List Nat} (sh : Shifted F) (no : No5 F) (ex : Exact label F) : Banned F := by
  intro x hx
  simp only [Minimal,Bool.or_eq_true,beq_iff_eq] at hx
  rcases hx with ((rfl|rfl)|rfl)|rfl
  · exact exclude1 sh no ex
  · exact exclude3 sh no ex
  · exact exclude25 sh no ex
  · exact exclude120 sh no ex
end K21''',file=f)
def join(name,a,ls):
    if len(ls)==1:return f'({name}{ls[0]} sh {a})'
    k=len(ls)//2
    return f'(combine {join(name,a,ls[:k])} {join(name,a,ls[k:])})'
with open('Bound.lean','w') as f:
    for k in range(len(starts)):print('import Block%d'%k,file=f)
    print('import Trace\n'+header,file=f)
    print('''theorem combine {p : Nat → Prop} {a b c : Nat}
    (u : ∀ j, a ≤ j → j < b → p j) (v : ∀ j, b ≤ j → j < c → p j) :
    ∀ j, a ≤ j → j < c → p j := by
  intro j h k
  by_cases t : j < b
  · exact u j h t
  · exact v j (by omega) k

theorem shifted_bound {F : List Nat} (nd : F.Nodup) (lt : ∀ z ∈ F, z < 2097152)
    (sh : Shifted F) (no : No5 F) (zero : 0 ∉ F) :
    F.length ≤ 2092585 ∧ (F.length = 2092585 → ∀ z, z ∈ F ↔ z ∈ P) := by
  have cv : ∀ j, 1 ≤ j → j < 4567 → Covers label F j :=
    '''+join('covers','no',starts)+'''
  have hall : ∀ i < 4567, Covers label F i := by
    intro i hi
    by_cases e : i = 0
    · subst i; exact ⟨0,⟨by decide,zero⟩,by decide +kernel⟩
    · exact cv i (by omega) hi
  obtain ⟨le,eq⟩ := packing nd lt hall
  refine ⟨le,?_⟩
  intro h
  have ex := eq h
  have ban := banned sh no ex
  have sm : ∀ j, 1 ≤ j → j < 4567 → Small label F j :=
    '''+join('small','ban',starts)+'''
  have sub : P ⊆ F := by
    intro z hz
    obtain ⟨lz,wz⟩ := mem_P hz
    apply Classical.byContradiction
    intro hn
    have hz' : Outside F z := ⟨lz,hn⟩
    have nz : label z ≠ 0 := by
      intro hh
      have e := ex.2 z 0 hz' ⟨by decide,zero⟩ (hh.trans (by decide +kernel))
      subst z
      exact (by decide : ¬ 5 ≤ wt 0) wz
    obtain ⟨y,hy,he,hw⟩ := sm (label z) (by omega) (ex.1 z hz')
    have := ex.2 y z hy hz' he
    subst y
    omega
  intro z
  refine ⟨?_,fun hz => sub hz⟩
  intro hz
  apply Classical.byContradiction
  intro hn
  have sub' : z :: P ⊆ F := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hh
    · exact hz
    · exact sub hh
  have bad := (List.nodup_cons.mpr ⟨hn,P_nodup⟩).length_le_of_subset sub'
  rw [List.length_cons,P_length] at bad
  omega

theorem e21_5 :
    (∀ F : List Nat, F.Nodup → (∀ z ∈ F, z < 2097152) → No5 F → F.length ≤ 2092585) ∧
    (P.Nodup ∧ (∀ z ∈ P, z < 2097152) ∧ No5 P ∧ P.length = 2092585) := by
  refine ⟨?_,P_nodup,fun _ hz => (mem_P hz).1,P_no5,P_length⟩
  intro F nd lt no
  obtain ⟨G,gn,gl,go,gz,ge⟩ := exists_no_zero_of_no5 F nd lt no
  obtain ⟨H,hn,hl,ho,hs,hz,he⟩ := shifted_exists G gn gl go gz
  rw [← ge,← he]
  exact (shifted_bound hn hl hs ho hz).1
#print axioms e21_5
#print axioms shifted_bound
end K21''',file=f)
