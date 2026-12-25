#!/usr/bin/env python3
"""Independent finite controls for C5 root-cap ownership (not a proof)."""
def require(ok, message):
    if not ok:
        raise ValueError(message)

MASK=(1<<32)-1
seed=934123
def rnd(n):
    global seed
    seed=(seed*1664525+1013904223)&MASK
    return seed%n

def graph():
    for _ in range(1000):
        g=[set() for _ in range(34)]
        def add(x,y): g[x].add(y);g[y].add(x)
        for i in range(5): add(i,(i+1)%5)
        st=[x for x in range(34) for _ in range(3-len(g[x]))]
        for i in range(len(st)-1,0,-1):
            j=rnd(i+1);st[i],st[j]=st[j],st[i]
        for i in range(0,len(st),2):
            x,y=st[i:i+2]
            if x==y or y in g[x]: break
            add(x,y)
        else:
            require(all(len(row)==3 for row in g),"noncubic")
            return g
    raise ValueError("graph generation exhausted")

def edge(x,y): return tuple(sorted((x,y)))
def cap(r,i):
    return 3 if i in (r,(r+1)%5) else 2 if i in ((r-1)%5,(r+2)%5) else 1

def words(g,i,x,k):
    a=[(i,(),i,x)]
    for d in range(k):
        for j,w,p,t in list(a):
            if len(w)!=d: continue
            for y in sorted(g[t]):
                if y!=p:a.append((j,w+(y,),t,y))
    return a

def key(p):return (1,p[0],p[1])
def ext(p,x):return (1,p[0],p[1]+(x,))

def tests():
    checked=cover_tests=collision_tests=cycle_tests=long_tests=full_roots=separated=0
    for i in range(5):
        for j in range(5):
            require(any(cap(r,i)==3 and cap(r,j)>=2 for r in range(5)),"missing ownership root")
    for _ in range(500):
        g=graph()
        X=[next(y for y in sorted(g[i]) if y not in ((i+1)%5,(i-1)%5)) for i in range(5)]
        W=[p for i,x in enumerate(X) for p in words(g,i,x,3)]
        RT=[]
        for r in range(5):
            tags={(0,i):edge(i,(i+1)%5) for i in range(5)}
            tags.update({key(p):edge(p[2],p[3]) for p in W if len(p[1])<=cap(r,p[0])})
            require(len(tags)==52,"wrong root tag count")
            RT.append(tags)
            image=set(tags.values());d=[99]*34;queue=[r,(r+1)%5]
            for v in queue:d[v]=0
            for x in queue:
                for y in sorted(g[x]):
                    if d[y]==99:d[y]=d[x]+1;queue.append(y)
            for x in range(34):
                for y in g[x]:
                    if x<y and min(d[x],d[y])<4:
                        cover_tests+=1
                        require(edge(x,y) in image,"missing actual edge from root cover")
        if all(len(set(z.values()))==51 for z in RT):full_roots+=1
        for a,p in enumerate(W):
            for q in W[a+1:]:
                if p[3]!=q[3] or max(len(p[1]),len(q[1]))>2:continue
                r=next((r for r in range(5) if cap(r,p[0])>len(p[1]) and cap(r,q[0])>len(q[1])),-1)
                if r<0:continue
                tags=RT[r]
                if p[2]==q[2]:
                    x=next(z for z in sorted(g[p[3]]) if z!=p[2])
                    require(tags[key(p)]==tags[key(q)] and tags[ext(p,x)]==tags[ext(q,x)]
                            and tags[key(p)]!=tags[ext(p,x)],"same predecessor collision")
                else:
                    require(tags[ext(p,q[2])]==tags[key(q)] and tags[ext(q,p[2])]==tags[key(p)]
                            and tags[key(p)]!=tags[key(q)] and ext(p,q[2])!=key(q)
                            and ext(q,p[2])!=key(p),"crossed collision")
                collision_tests+=1
        for p in W:
            if len(p[1])>2 or p[3]>=5:continue
            tags=RT[p[0]]
            other=sorted(g[p[3]]-{p[2]})
            base=[v for k,v in tags.items() if k[0]==0 or k[2]==()]
            require(all(tags[ext(p,x)] in base for x in other),"base tag collision")
            require(tags[ext(p,other[0])]!=tags[ext(p,other[1])],"base edge value collision")
            cycle_tests+=1
        S=[p for p in W if len(p[1])<=1]
        L=[p for p in W if len(p[1])==2]
        ST={p[3] for p in S}
        if len(ST)==15 and all(p[3]>=5 for p in S) and all(p[3]>=5 and p[3] not in ST for p in L):
            separated+=1;rep={};assigned={};nonrep=0
            for p in L:
                if p[3] not in rep:rep[p[3]]=p;continue
                q=rep[p[3]];nonrep+=1
                require(p[2]!=q[2],"previous-word injection failed")
                r=next(r for r in range(5) if cap(r,p[0])==3 and cap(r,q[0])>=2)
                tags=RT[r]
                require(tags[ext(p,q[2])]==tags[key(q)] and ext(p,q[2])!=key(q),"long ownership")
                if r in assigned:
                    require(assigned[r]!=ext(p,q[2]),"same extended owner")
                    require(len(set(tags.values()))<51,"two collisions with at most one excess")
                assigned[r]=ext(p,q[2]);long_tests+=1
            require(nonrep>=6,"nonrepresentative deficit")
        checked+=1
    require(full_roots==0,"a graph covered all five roots")
    require(separated>0 and long_tests>0,"missing ownership stress case")
    print(checked,cover_tests,collision_tests,cycle_tests,long_tests,separated,full_roots)

if __name__=="__main__":tests()
