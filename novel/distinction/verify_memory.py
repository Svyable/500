"""Independent finite check. Enumerate partitions of all run/time positions.
Each block is a full state. Acyclic functional graphs admit strict scores.
Unobserved transitions can be completed arbitrarily. Hidden slots may be
reused across distinct visible symbols.
"""
from itertools import product
from collections import Counter

def diagrams(K,n):
    labels=[0]*(K*n)
    def assign(i,states):
        if i<K*n:
            for a in range(states+1):
                if any(labels[j]==a for j in range(i%n,i,n)):
                    continue
                labels[i]=a
                yield from assign(i+1,max(states,a+1))
            return
        nxt={}
        for i,x in enumerate(labels):
            if i%n==n-1:
                continue
            if nxt.setdefault(x,labels[i+1])!=labels[i+1]:
                return
        for x in nxt:
            seen=set()
            while x in nxt:
                if x in seen:
                    return
                seen.add(x)
                x=nxt[x]
        yield tuple(labels)
    yield from assign(0,0)

def cost(word,diagram):
    symbols={}
    for i,x in enumerate(diagram):
        z=word[i%len(word)]
        if symbols.setdefault(x,z)!=z:
            return len(diagram)+1
    return max(Counter(symbols.values()).values())

def formula(word,K):
    for d in range(1,len(word)+1):
        if any(word[d:]==word[d-g:len(word)-g] for g in range(1,d+1)):
            return max(word.count(z)+(K-1)*word[:d].count(z) for z in set(word))
    raise AssertionError

if __name__=='__main__':
    total=0
    for K,limit in [(2,4),(3,3)]:
        for n in range(1,limit+1):
            ds=list(diagrams(K,n))
            for word in product(range(3),repeat=n):
                assert min(cost(word,p) for p in ds)==formula(word,K), (word,K)
                total+=1
    print('Exact unrestricted memory verified for',total,'word/seed-count pairs')
