from itertools import combinations
from collections import Counter
def deck(s,k):
    path=[]
    parents=[]
    for char in s:
        if char == '[':
            path.append(len(parents))
            parents.append(path[-2] if len(path)>1 else -1)
        else: path.pop()
    assert not path and len(parents)==17
    result=Counter()
    for cuts in combinations(range(1,17),k):
        sizes=[1]*17
        for i in range(16,0,-1):
            if i not in cuts: sizes[parents[i]]+=sizes[i]
        result[sizes[0],tuple(sorted(sizes[i] for i in cuts))]+=1
    return result
a='[[[[[]]][][][][]][[[][]][[]][[]]]]'
b='[[[[[]]][[]][][]][[[][]][[]][][]]]'
for k in range(5):
    x,y=deck(a,k),deck(b,k)
    assert (x==y)==(k<4)
    print(k,sum(x.values()),len(x),next(iter((x-y).items()),None))
