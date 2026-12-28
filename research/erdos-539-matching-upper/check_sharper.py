from fractions import Fraction as Q

def check(condition):
    if not condition:
        raise RuntimeError("certificate control failed")

for w in range(3, 101):
    c = Q(3) + Q(2, w*w)
    d = Q(4)
    for s in range(6):
        t = 2**s
        check(c <= Q(4,5)*5**t)
        check(d <= Q(1,2)*8**t)
        if w >= 100:
            check((1-Q(1,w)+Q(1,w*w))**t >= Q(99,100)**t)
        c, d = c*c+2*d, 2*d*d
for s in range(5, 17):
    t = 2**s
    for j in range(101):
        u = Q(13,5)*t + Q(13,5)*t*Q(j,100)
        L = u*u
        e = Q(413,250)*t + 2*t*(L+Q(t,50))/(4*t-1)-L/2
        check(e <= Q(39,40)*u)
t=32
u=Q(26,5)*t
L=u*u
e=Q(413,250)*t+2*t*(L+Q(t,50))/(4*t-1)-L/2
check(e>Q(9,10)*u)
print("Positive/ordinary recurrence, size budget, exact scalar grid, and C=9/10 mutant control passed.")
