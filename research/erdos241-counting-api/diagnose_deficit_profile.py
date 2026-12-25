"""Numerical diagnostic only (not part of CI; needs numpy): for an optimal step profile f on [0,1] with n steps,
compute E_n = ||f*f||_2^2, the threefold density h = f*f*f~ (law of c+d-b),
and the fourfold density g (law of a+b-c-d).  Reports
  * KKT flatness: h = E_n on the support (first variation of ||f*f||^2 is 4h),
  * max h outside [0,1],
  * the deficit envelope ratio  sup_t g(t)(2+|t|)/(2 g(0)).
"""
import numpy as np, sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 200
m=int(sys.argv[2]) if len(sys.argv)>2 else 8
def piece(p):
    N=n*m; f=np.repeat(p*n,m); dx=1/N
    ff=np.convolve(f,f)*dx; h=np.convolve(ff,f[::-1])*dx
    g=np.convolve(ff,ff[::-1])*dx
    return f,ff,h,g,dx,N
# exponentiated-gradient on the simplex for E(p)=||f*f||^2 (step-exact gradient via knots)
def energy_grad(p):
    c=np.convolve(p,p)*n; v=np.concatenate([[0],c,[0]])
    E=np.sum(v[:-1]**2+v[:-1]*v[1:]+v[1:]**2)/(3*n)
    dv=np.zeros_like(v); dv[:-1]+=(2*v[:-1]+v[1:])/(3*n); dv[1:]+=(v[:-1]+2*v[1:])/(3*n)
    gr=2*n*np.correlate(dv[1:-1],p,mode='valid')
    return E,gr
p=np.ones(n)/n
for it in range(40000):
    E,gr=energy_grad(p)
    p=p*np.exp(-0.5*(gr-np.dot(gr,p))/np.max(np.abs(gr)))
    p/=p.sum()
E,gr=energy_grad(p)
f,ff,h,g,dx,N=piece(p)
s=(np.arange(len(h))-(N-1))*dx
inside=(s>=0)&(s<=1)
t=(np.arange(len(g))-(len(g)-1)//2)*dx
g0=g[(len(g)-1)//2]
env=np.max(g*(2+np.abs(t))/(2*g0))
print(f"n={n} E_n={E:.7f} gradient spread on support={(gr.max()-gr.min())/gr.mean():.2e}")
print(f"h on [0.05,0.95]: min {h[(s>.05)&(s<.95)].min():.7f} max {h[(s>.05)&(s<.95)].max():.7f}")
print(f"max h on [0,1] {h[inside].max():.6f}; max h outside [0,1] {h[~inside].max():.6f}")
print(f"deficit envelope ratio sup g(t)(2+|t|)/(2g(0)) = {env:.6f}")
np.save(f'p{n}.npy',p)
i=np.argmax(g*(2+np.abs(t))/(2*g0)); print("envelope max at t=",t[i])
j=np.argmax(np.where(inside,h,0)); print("max h on [0,1] at s=",s[j])
