"""Exact checker for DeficitMoment.lean (pure Python, integers only).

Checks, for every B3 set A with 0 = min A and max A <= 22 (788 sets) and every
integer shift x in [-3D-2, 3D+2]:
  * first-moment identity  Q(x) x = 2 (sum_a a T(a-x) - sum_a a T(x+a));
  * weights T(a-x), T(x+a) <= 2 when x is not in A-A (Green's threefold bound);
  * deficit inequality  Q(x)(2D+|x|) <= 4kD  off A-A, and strict Q(x) < 2k;
  * diameter form  Q(x)|x| <= 2D(2k-Q(x)).
Also: the identity on 400 random non-B3 sets, the two falsifiers, and the
sharpness family {0,1,D-3,D}, D = 13..80 (B3, x = 2D-4 off A-A, Q = 4,
ratio (D-1)/D).
"""
import itertools, random

def isB3(A):
    seen = set()
    for m in itertools.combinations_with_replacement(sorted(A), 3):
        t = sum(m)
        if t in seen:
            return False
        seen.add(t)
    return True

def tables(A):
    T, Q = {}, {}
    for u in A:
        for v in A:
            for w in A:
                T[u + v - w] = T.get(u + v - w, 0) + 1
    for s, c in T.items():
        for d in A:
            Q[s - d] = Q.get(s - d, 0) + c
    return T, Q

def check_identity(A, xs):
    T, Q = tables(A)
    for x in xs:
        q = Q.get(x, 0)
        lhs = q * x
        rhs = 2 * (sum(a * T.get(a - x, 0) for a in A) - sum(a * T.get(x + a, 0) for a in A))
        if lhs != rhs:
            raise SystemExit(f"identity fails {A} {x}")
        if sum(T.get(a - x, 0) for a in A) != q or sum(T.get(x + a, 0) for a in A) != q:
            raise SystemExit(f"mass fails {A} {x}")
    return T, Q

def need(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)

M = 22
sets = []
def rec(A, start):
    if len(A) >= 2:
        sets.append(tuple(A))
    for n in range(start, M + 1):
        B = A + [n]
        if isB3(B):
            rec(B, n + 1)
rec([0], 1)

checks = 0
best = (0, 1, None)
for A in sets:
    D = max(A) - min(A); k = len(A)
    xs = range(-3 * D - 2, 3 * D + 3)
    T, Q = check_identity(A, xs)
    diffs = {a - b for a in A for b in A}
    for x in xs:
        if x in diffs:
            continue
        q = Q.get(x, 0)
        if any(T.get(a - x, 0) > 2 or T.get(x + a, 0) > 2 for a in A):
            raise SystemExit(f"weight > 2: {A} {x}")
        if not q * (2 * D + abs(x)) <= 4 * k * D:
            raise SystemExit(f"deficit fails {A} {x}")
        if not q < 2 * k:
            raise SystemExit(f"strict Lemma 16 fails {A} {x}")
        if not q * abs(x) <= 2 * D * (2 * k - q):
            raise SystemExit(f"diameter form fails {A} {x}")
        if q * (2 * D + abs(x)) * best[1] > best[0] * 4 * k * D:
            best = (q * (2 * D + abs(x)), 4 * k * D, (A, x, q))
        checks += 1
need(len(sets) == 788, 'len(sets) == 788')

random.seed(241)
for _ in range(400):
    A = sorted(random.sample(range(0, 30), random.randint(2, 7)))
    check_identity(A, range(-70, 71))

# falsifiers
T, Q = tables((0, 1, 2))
need(not isB3((0, 1, 2)) and 3 not in {a - b for a in (0, 1, 2) for b in (0, 1, 2)}, 'not isB3((0, 1, 2)) and 3 not in {a - b for a in (0, 1, 2) for b in (0, 1, 2)}')
need(Q[3] == 4 and Q[3] * (2 * 2 + 3) == 28 > 24 == 4 * 3 * 2, 'Q[3] == 4 and Q[3] * (2 * 2 + 3) == 28 > 24 == 4 * 3 * 2')
T, Q = tables((0, 1, 4))
need(isB3((0, 1, 4)) and Q[4] == 8 and Q[4] * (2 * 4 + 4) == 96 > 48 == 4 * 3 * 4, 'isB3((0, 1, 4)) and Q[4] == 8 and Q[4] * (2 * 4 + 4) == 96 > 48 == 4 * 3 * 4')

# sharpness family
for D in range(13, 81):
    A = (0, 1, D - 3, D)
    need(isB3(A), 'isB3(A)')
    need(2 * D - 4 not in {a - b for a in A for b in A}, '2 * D - 4 not in {a - b for a in A for b in A}')
    T, Q = tables(A)
    need(Q[2 * D - 4] == 4, 'Q[2 * D - 4] == 4')
    need(Q[2 * D - 4] * (2 * D + 2 * D - 4) == 16 * (D - 1) and 4 * 4 * D == 16 * D, 'Q[2 * D - 4] * (2 * D + 2 * D - 4) == 16 * (D - 1) and 4 * 4 * D == 16 * D')

print(f"ok: {len(sets)} B3 sets, {checks} off-difference shifts, max ratio "
      f"{best[0]}/{best[1]} at {best[2]}, 400 random identity sets, "
      f"falsifiers, sharpness family D=13..80")
