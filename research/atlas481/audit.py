"""Independent check of the multiplier collision proposal at order 718."""
from itertools import permutations
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

n = 718
v = n*n+n+1
assert n == 2*359 and all(359 % k for k in range(2,19))
assert v == prod([3,7,13,31,61]) == 516243
# Multiplicative closure, with no imposed cap on word length.
H = {1}
todo = [1]
while todo:
    x = todo.pop()
    for p in (2,359):
        z = x*p % v
        if z not in H:
            H.add(z)
            todo.append(z)
assert len(H) == 180 and all(gcd(x,v)==1 for x in H)
assert H == {pow(2,i,v)*pow(359,j,v)%v for i in range(60) for j in range(60)}
diffs = [(x-y)%v for x,y in permutations(H,2)]
assert 0 not in diffs and len(set(diffs)) == len(diffs) == 32220
print(len(H), "multipliers,", len(diffs), "distinct differences")
assert gcd(2**10-1,v) == 93
assert not any(t*(t-1)+1 == 93 for t in range(n+2))
print("The multiplier 1024 would have 93 fixed elements in the cyclic group.")

# Replay the exact object carried by the kernel certificate.
from ast import literal_eval
from pathlib import Path
import re
source = Path("Normalized.lean").read_text()
rows = literal_eval(re.search(r"def H : List Nat := (\[.*\])", source)[1])
table = int(re.search(r"def table : Nat := (0x[0-9a-f]+)", source)[1], 16)
assert rows == sorted(H)
assert len({x%403 for x in H}) == len(H)
assert table == sum((x//403+1) << (11*(x%403)) for x in H)
assert all(a==b or b==1 or (a+v+1-b)%v not in H for a in H for b in H)

# Sanity checks for the joint and reflection examples.
n = 229*2927*83
v = n*n+n+1
assert n == 55633489 and v % 361 and v % 19 == 0
assert (gcd(v,228), gcd(v,2926), gcd(v,228,2926)) == (57,133,19)
assert gcd(v,229*2927-1) == 19
assert (8*7+1,12*11+1) == (57,133)
assert [i for i in range(7) if (i*i+i+1)%7 == 0] == [2,4]
assert 13%7 == 223%7 == 293%7 == 6
assert gcd(222,292) == 2
assert all((i*i+i+1)%9 for i in range(9))
print("Joint and reflection arithmetic checks passed.")

points = [pow(2,i,73) for i in range(9)]
assert points == [1,2,4,8,16,32,64,55,37]
assert sorted((a-b)%73 for a,b in permutations(points,2)) == list(range(1,73))
from math import isqrt
for n, q in [(119,7),(143,11),(287,7)]:
    v = n*n+n+1
    assert all(v%i for i in range(2,isqrt(v)+1))
    t = n+1
    while t%2 == 0:
        t //= 2
    assert t in (3,9,15) and n%q == 0
    assert q**(t//3) <= (q-1)*v and pow(q,t,v) != 1
print("Order eight and prime-group exclusions passed.")
