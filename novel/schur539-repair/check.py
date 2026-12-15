#!/usr/bin/env python3
"""Complementary-pair and recoloring charge for McKenna's 538 seeds.
Seed data: Adam McKenna, CC BY 4.0, doi:10.5281/zenodo.23937655.
https://github.com/mysticflounder/schur-538/tree/47c01b341b74ef5620c5e3f858c527cd266e212b
"""
import json
from collections import Counter

SEEDS = {
    'A': '1214532151415455221412131223442151413435231512441225413135322515141312233421314255522313123452214421513353131415524432213122432215151435332141216142453215141545512141216362141216145641516161626666141316564651614166626616161626666166616666666666666636616166666666666666666666666666666666666366666661666666161666666261666666266616666564656131416666261616156465416121412636121412156451415123542416121412335141515122342213122344255141313523151244122543213132255524131243322131415152235313145221442151325343141512443221312141225545141512354121',
    'B': '1214532151415455221412131223442151413435231512441225413135322515141312233421314255522313123452214421513353131415524432213122432215151435332141216142453215141546512141216362141216145241516161626666141316564651616666626616661626664166656666661666666636656666666366666666666666616666661666666366666661665666561654666261616166266614151524656135416666261516151425456121412636121412155451415123542416121412335341515122343233122344255541313533151244122543213132255524131243322131415152235313145221442151325343145512443221312141225545143512354121',
}
N = 538

def require(ok, message):
    if not ok:
        raise ValueError(message)

def check_seed(s):
    require(len(s) == N and set(s) == set('123456'), 'seed length/colors')
    c = [0] + list(map(int, s))
    for x in range(1, N+1):
        for y in range(x, N-x+1):
            require(not c[x] == c[y] == c[x+y], 'seed triple')
    return c

def blockers(c, x, k):
    edges = set()
    for a in range(1, N+1):
        for b in (x-a, x+a):
            if a <= b <= N and a != x and b != x and c[a] == c[b] == k:
                edges.add((a,b))
    if 2*x <= N and c[2*x] == k:
        edges.add((2*x,2*x))
    return edges

def greedy_matching(edges):
    degree = Counter(v for e in edges for v in set(e))
    chosen, used = [], set()
    for a,b in sorted(edges, key=lambda e: (e[0] != e[1], degree[e[0]]+degree[e[1]], e)):
        if a not in used and b not in used:
            chosen.append((a,b))
            used.update((a,b))
    return chosen

def verify_matching(c, x, k, matching):
    used = set()
    for a,b in matching:
        require(1 <= a <= b <= N and x not in (a,b), 'block range')
        require(c[a] == c[b] == k, 'block color')
        require(a+b == x or b-a == x or a == b == 2*x, 'block equation')
        require(not used.intersection((a,b)), 'block overlap')
        used.update((a,b))

def bound(c):
    rows = []
    for j in range(1,7):
        initial = [(x,N+1-x) for x in range(1,(N+1)//2+1)
                   if c[x] == c[N+1-x] == j]
        if not initial:
            rows.append({'color':j,'pairs':0,'charge':0,'bound':0})
            continue
        best = None
        for x,y in initial:
            ms = [(z,k,greedy_matching(blockers(c,z,k)))
                  for z in (x,y) for k in range(1,7) if k != j]
            charge = min(len(m) for _,_,m in ms)
            if best is None or charge > best[0]:
                best = (charge,x,y,ms)
        charge,x,y,ms = best
        for z,k,m in ms:
            verify_matching(c,z,k,m)
        rows.append({'color':j,'pairs':len(initial),'pair':[x,y],
                     'charge':charge,'bound':len(initial)+charge})
    return rows

if __name__ == '__main__':
    result = {key:bound(check_seed(s)) for key,s in SEEDS.items()}
    expected = {'A':[75,53,39,41,39,76], 'B':[75,57,41,43,41,68]}
    for key, rows in result.items():
        require([r['bound'] for r in rows] == expected[key], 'bound drift')
    print(json.dumps(result,indent=2))
