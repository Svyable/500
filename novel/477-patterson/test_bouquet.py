from itertools import permutations

def local(m):
    for x,y,z in permutations(range(1,m+1),3):
        weights = {abs(x-a) for a in range(m+1) if a not in (x,y,z)}
        if len(weights | {y,abs(y-z)}) == m:
            return True
    return False

def check(h,k):
    n = 2*h+1
    total = 2*k*n
    edges = [(0,j*n) for j in range(1,2*k+1)]
    for i in range(k):
        a,b = 1+i*n,1+(2*k-1-i)*n
        for w in range(1,n):
            p,q = (h-1,h) if w==1 else (h,n-1) if w==h else (0,w)
            edges.append((a+p,b+q))
            p,q = (h,1) if w==h-1 else (n-1,h) if w==h else (w,0)
            edges.append((a+p,b+q))
    assert sorted(y-x for x,y in edges) == list(range(1,total+1))
    graph = [set() for _ in range(total+1)]
    for x,y in edges:
        graph[x].add(y)
        graph[y].add(x)
    used = {0}
    assert len(graph[0]) == 2*k
    for root in graph[0]:
        center,mid = sorted(graph[root]-{0},key=lambda x:-len(graph[x]))
        assert len(graph[center])==n-3 and len(graph[mid])==2
        tip, = graph[mid]-{root}
        leaves = graph[center]-{root}
        assert all(len(graph[x])==1 for x in leaves|{tip})
        branch = {root,center,mid,tip}|leaves
        assert len(branch)==n and used.isdisjoint(branch)
        used.update(branch)
    assert len(used)==total+1

for m in range(5,41):
    assert local(m)==(m%3==0 or m%4==0)
for h in range(3,101):
    for k in range(1,13):
        check(h,k)
print("36 local sizes and 1176 bouquets passed")
