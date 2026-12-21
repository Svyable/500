"""Independent integer check of the large path stream. Usage: python3 large.py P k X."""
from array import array
from fractions import Fraction
from math import isqrt, prod
import sys

if not __debug__:
    raise SystemExit("assertions required")
P, k, X = map(int, sys.argv[1:])
assert 5 <= P <= 5000 and k in (1, 2) and 10 <= X <= 600000000
primes = [p for p in range(2, P+1) if all(p%d for d in range(2,isqrt(p)+1))]
D = prod(Fraction(p-1,p) for p in primes)
unit = 10**14
smooth = bytearray(X+1)
c3 = c5 = 0

# Unlike the generator, enumerate the unique nondecreasing prime lists by DFS.
def visit(x, start):
    global c3, c5
    assert not smooth[x]
    smooth[x] = 1
    if 3*x <= X:
        w = (unit+x-1)//x
        c3 += w
        if 5*x <= X and x%3:
            c5 += w
    for i in range(start,len(primes)):
        y = x*primes[i]
        if y > X:
            break
        visit(y, i)

visit(1, 0)
L = array('I',[0])*(X+1)
R = array('I',[0])*(X+1)
last = weight = rows = 0
for line in sys.stdin.buffer:
    b, side, *path = map(int,line.split())
    assert last <= b <= X and side in (0,1) and path and len(path)%2 == 0
    left, right = (L,R) if side == 0 else (R,L)
    gain = 0
    for x,y in zip(path[::2],path[1::2]):
        assert 0 < x <= b and 0 < y <= b and x != y
        assert smooth[x] and smooth[y] and k*x*y%(x+y) == 0 and not right[y]
        z = left[x]
        if z:
            assert right[z] == x
            right[z] = 0
        else:
            gain += 1
        left[x] = y
        right[y] = x
    assert gain == 1
    weight += unit//b
    rows += 1
    last = b
assert rows > 0
prefix = 1-D*Fraction(weight,2*unit)
saving = (1-D*Fraction(c3,unit))/9 + (Fraction(2,3)-D*Fraction(c5,unit))/25
bound = prefix-saving
print("parameters",P,k,X,"rows",rows,"last",last,"weight",weight,"tail",c3,c5)
print("upper",bound,"decimal",float(bound),"prefix",float(prefix))

# Pin both conclusions separately. The prefix alone must beat 73/100.
targets = {
    (821,1,240000000): (18242752,240000000,649673437210784,1176596380569783,785389915149028,729324,726660),
    (307,2,100000000): (4168122,99999999,560339047474259,1019113437640371,680072383365165,727841,726486),
}
if (P,k,X) in targets:
    *receipt, a, b = targets[P,k,X]
    assert [rows,last,weight,c3,c5] == receipt
    assert prefix < Fraction(a,10**6) < Fraction(73,100)
    assert bound < Fraction(b,10**6) < prefix
    print("checked strict bounds in millionths",a,b)
