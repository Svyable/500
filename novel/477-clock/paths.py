def valid(a):
 n=len(a);r=list(range(n+1))
 for d,i in enumerate(a,1):
  u,v=r[i],r[i+d]
  if u==v:return False
  r=[v if j==u else j for j in r]
 return True
g={()}
for n in range(1,12):
 f=set()
 for a in g:
  b=a+(0,)
  for d in range(n):
   for i in range(n-d):
    c=b[:d]+(i,)+b[d+1:]
    if c.count(0)<=2 and valid(c):f.add(c)
 g=f
 def path(a):
  l=list(a)+[d+x for d,x in enumerate(a,1)]
  return max(map(l.count,set(l)))<=2
 p=list(filter(path,g))
 assert bool(p)==(n<=6)
 print(n,len(g),len(p),p[:1],flush=True)
