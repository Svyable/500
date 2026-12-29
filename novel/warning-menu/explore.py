"""Reproduce the collision and compare arbitrary small menus. Python 3, no packages."""
from collections import Counter
from itertools import combinations, product
from json import dumps

BAD = ((0,0,1,0,2), (0,1,0,2,0), (0,1,1,2,2), (0,0,0,1,2))
GOOD = ((0,0,0,1,2), (0,1,2,0,0), (0,1,2,1,2), (0,0,0,1,2))

def replacement(new, old, limits):
    """Return None on success, otherwise a site and a separating attack.
    Rows are sites and columns are plan labels. Option IDs must be hashable.
    """
    if not old or len(new) != len(old) or len(limits) != len(old):
        raise ValueError("Supply one budget and one row per site in both menus")
    if not old[0] or any(len(row) != len(old[0]) for m in (new, old) for row in m):
        raise ValueError("Plan labels must match")
    for i,(f,g,d) in enumerate(zip(new,old,limits)):
        if type(d) is not int or d < 0:
            raise ValueError("Budgets must be nonnegative integers")
        if not d or len(set(g)) <= d:
            continue
        rep = {}
        for j,x in enumerate(f):
            k = rep.setdefault(x,j)
            if g[k] == g[j]:
                continue
            plans = {g[k]:k, g[j]:j}
            for t,y in enumerate(g):
                if len(plans) == d+1:
                    break
                plans.setdefault(y,t)
            return dict(site=i, plans=list(plans.values()),
                        disable=list(dict.fromkeys(f[t] for t in plans.values())),
                        old_options=list(plans))
    return None

def signature(menu):
    return [Counter(row) for row in menu], [
        sum(row[j] != row[k] for row in menu)
        for j,k in combinations(range(len(menu[0])),2)]

def worst(menu):
    values = []
    for x in product(range(3), repeat=len(menu)):
        losses = [sum(a == b for a,b in zip(p,x)) for p in zip(*menu)]
        values.append((min(losses),x,losses))
    cost,x,losses = max(values)
    return dict(events=len(values),budget=cost,outage=x,losses=losses)

def brute(f,g,d):
    def hits(row):
        return [set(i for i,a in enumerate(row) if a in options)
                for options in combinations(set(row), min(len(set(row)),d))]
    return all(any(s <= t for t in hits(g)) for s in hits(f))

def main():
    if signature(BAD) != signature(GOOD):
        raise AssertionError("signature mismatch")
    checks = 0
    for f,g,d in product(product(range(3),repeat=4),product(range(3),repeat=4),range(4)):
        cert = replacement([f],[g],[d])
        if (cert is None) != brute(f,g,d):
            raise AssertionError((f,g,d,cert))
        if cert is not None:
            if len(cert["disable"]) > d or len(set(g[j] for j in cert["plans"])) <= d:
                raise AssertionError(cert)
            if any(f[j] not in cert["disable"] for j in cert["plans"]):
                raise AssertionError(cert)
        checks += 1
    print(dumps(dict(local_checks=checks,bad=worst(BAD),good=worst(GOOD),
                     separation=replacement(BAD,GOOD,[1]*4)),indent=2))

if __name__ == "__main__":
    main()
