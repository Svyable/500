from itertools import combinations, product
U=list(range(5)); V=list(range(5,10))
P=[set(U)]
for K in combinations(range(5),1): P.append({U[a] for a in K}|{V[a] for a in range(5) if a not in K})
for K in combinations(range(5),2): P.append({V[a] for a in K}|{U[a] for a in range(5) if a not in K})
masks=[sum(1<<x for x in e) for e in P]
proper=[c for c in range(1<<10) if all(not((m&c)==m or (m&c)==0) for m in masks)]
print("proper UV colorings",len(proper))
# bit=1 means red
def states(c):
    return [((c>>i)&1, (c>>(i+5))&1) for i in range(5)]
good=[]
for pat in product(range(4),repeat=5):  # pat bits: 1=r,2=b
    ok=True
    for c in proper:
        st=states(c)
        if all(not((p&1) and s==(1,1)) and not((p&2) and s==(0,0)) for p,s in zip(pat,st)):
            ok=False;break
    if ok: good.append(pat)
print(len(good))
# minimal good patterns
names={0:'00',1:'r',2:'b',3:'rb'}
mins=[g for g in good if not any(h!=g and all((a&b)==a for a,b in zip(h,g)) for h in good)]
for g in mins: print([names[x] for x in g])
