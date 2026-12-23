rows=[set([int(l.split()[0])]+list(map(int,l.split()[2:]))) for l in open('21.txt')]
owner={z:i for i,r in enumerate(rows) for z in r}
def run(x):
 known={};deps={};Q=[(x,1,[])]
 Q.extend((z,1,[]) for z in {z^(3<<j) for z in owner for j in range(20) if z>>j&3==1 and z^(3<<j) not in owner})
 for z,b,why in Q:
    if z in known:
        if known[z]!=b:
            deps[z,b]=why
            break
        continue
    known[z]=b;deps[z,b]=why
    if z in owner:
        row=rows[owner[z]]
        if not b:Q.extend((y,1,[(z,b)]) for y in row if y!=z)
        else:
            left=[y for y in row if not known.get(y,False)]
            if len(left)<=1:
                y=left[0] if left else z
                Q.append((y,0,[(t,1) for t in row if t!=y]))
    for j in range(20):
        if ((z>>j)&3)==(2 if b else 1):
            y=z^(3<<j)
            if y in owner:Q.append((y,b,[(z,b)]))
 else:raise ValueError()
 out={}
 def rec(key):
    if key in out:return
    for d in deps[key]:rec(d)
    out[key]=deps[key]
 rec((z,b));rec((z,1-b))
 return out
if __name__=='__main__':
 for x in [1,3,25,120]:
    d=run(x);print(x,len(d),list(d.items())[:8])
