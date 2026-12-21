"""Directly falsify the all-relabelings mixed-average shortcut."""
from itertools import combinations
V = range(8)
triples = list(combinations(V,3))
cycle = [(i,(i+1)%8) for i in V]
def worst(s):
    return min(sum(i in s or (i != c and j in s) for i,j in cycle)
               for c in V if c not in s)
def mixed(A):
    return sum((0,4,11,0)[len(set(A).intersection(s))]*worst(s) for s in triples)
values = [mixed(a) for a in triples]
if max(values) != 1191 or max(map(worst,triples)) != 5:
    raise ArithmeticError("unexpected eight-cycle score")
print("Eight-cycle, 56 splits. Best mixed total",max(values),"target",150*len(cycle),"optimum 5/8")
