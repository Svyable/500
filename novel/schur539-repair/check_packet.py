"""Fixed, independently checked 2/3-pair packet lower bounds.
Uses the original attributed seeds and elementary blocker checker in check.py.
No optimization solver, no assumption that a seed is maximal.
"""
from itertools import product
from functools import lru_cache
import json
from check import SEEDS, check_seed, blockers, greedy_matching, require

PACKETS = {
    "A": [(49,96,146),(18,31,17),(68,24,39),(29,53,141),(112,9,5),(145,264,226)],
    "B": [(49,21),(18,31,114),(24,68,39),(29,141,35),(112,9,5),(145,264,224)],
}
EXPECTED = {"A":[78,61,47,49,49,79], "B":[77,64,51,53,51,71]}

def verify_packet(c, j, packet):
    pairs = [x for x in range(1,270) if c[x] == c[539-x] == j]
    require(len(set(packet)) == len(packet) and all(x in pairs for x in packet),
            "invalid complementary packet")
    options = [[(x,k) for x in (p,539-p) for k in range(1,7) if k != j]
               for p in packet]
    @lru_cache(None)
    def E(x,k):
        return blockers(c,x,k)
    @lru_cache(None)
    def packing(k,xs):
        edges=set().union(*(E(x,k) for x in xs))
        chosen=greedy_matching(edges)
        used=set()
        for a,b in chosen:
            require(1<=a<=b<=538 and c[a]==c[b]==k, "range/color")
            require(any(x not in (a,b) and (a+b==x or b-a==x or a==b==2*x)
                        for x in xs), "not a blocker")
            require(not used.intersection((a,b)), "overlapping matching")
            used.update((a,b))
        return len(chosen)
    best=10000
    ncases=0
    for assignment in product(*options):
        by={}
        for x,k in assignment: by.setdefault(k,[]).append(x)
        charge=sum(max(packing(k,tuple(sorted(xs))),*(packing(k,(x,)) for x in xs))
                   for k,xs in by.items())
        best=min(best,charge)
        ncases+=1
    require(ncases==10**len(packet),"incomplete enumeration")
    return {"color":j,"pairs":len(pairs),"packet":packet,"cases":ncases,
            "extra_charge":best,"bound":len(pairs)+best}

if __name__ == "__main__":
    result={}
    for name,s in SEEDS.items():
        c=check_seed(s)
        rows=[verify_packet(c,j,p) for j,p in enumerate(PACKETS[name],1)]
        require([r["bound"] for r in rows]==EXPECTED[name],"bound drift")
        result[name]=rows
    print(json.dumps(result,indent=2))
