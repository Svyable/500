"""Independent W4 check. Rows are sites and columns are named plans."""
from itertools import combinations, product
from collections import Counter

A = ("000", "011", "101", "022", "202", "003", "031")
B = ("000", "011", "022", "101", "202", "003", "031")

def build(block):
    plans = []
    for i, j in product(range(5), repeat=2):
        if min(i,j) >= 3:
            i,j = (3,j+2) if i == 3 else (j+2,3)
        plans.append(block[i] + block[j] + str(int(max(i,j) >= 3)))
    if len(set(plans)) != 25:
        raise ValueError("Duplicate plan")
    return plans

def signature(plans):
    return (tuple(Counter(row) for row in zip(*plans)),
            tuple(sum(x != y for x,y in zip(a,b)) for a,b in combinations(plans,2)))

def score(plans):
    def cost(event):
        return min(sum(x == y for x,y in zip(p,event)) for p in plans)
    return max((cost(e), ''.join(e)) for e in product("0123", repeat=7))

if __name__ == "__main__":
    a,b = build(A),build(B)
    if signature(a) != signature(b):
        raise ValueError("The summaries differ")
    for plans,budget in [(a,4),(b,2)]:
        result = score(plans)
        if result[0] != budget:
            raise ValueError(result)
        print("25 distinct plans, 16384 events, worst loss and witness",result)
    print("28 labelled counts and 300 distances match")
