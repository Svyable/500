import numpy as np
from scipy.optimize import minimize
from itertools import combinations
from multiprocessing import Pool
from anchors import P as sites
P=[(x,y) for x,y,_ in sites]
i,j,k=np.array(list(combinations(range(11),3))).T
row=np.arange(len(i))
def area(z):
 x,y=z[:11],z[11:22]
 return (x[j]-x[i])*(y[k]-y[i])-(y[j]-y[i])*(x[k]-x[i])
def run(seed):
 rng=np.random.default_rng(seed)
 z=rng.uniform(size=23)
 if seed%3==1:z[:22]=np.clip((np.array(P)/[6,9]).T.ravel()+rng.normal(size=22)*rng.uniform(.005,.22),0,1)
 if seed%3==2:
  t=np.arange(8)*np.pi/4+rng.uniform(-.39,.39,size=8)
  a=np.array([np.cos(t),np.sin(t)])
  z[:8],z[11:19]=.5+.5*a/np.abs(a).max(axis=0)
 z[-1]=0
 s=np.where(area(z)>=0,1,-1)
 def jac(z):
  x,y=z[:11],z[11:22]
  J=np.zeros((165,23))
  for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
   J[row,a]=s*(y[b]-y[c]);J[row,a+11]=s*(x[c]-x[b])
  J[:,-1]=-1
  return J
 r=minimize(lambda z:-z[-1],z,jac=lambda z:-np.eye(23)[-1],method='SLSQP',bounds=[(0,1)]*23,constraints=dict(type='ineq',fun=lambda z:area(z)*s-z[-1],jac=jac),options=dict(ftol=1e-11,maxiter=100))
 w=np.rint(r.x*54000000).astype(np.int64)
 return int(abs(area(w)).min()),seed,w[:22].tolist()
if __name__=='__main__':
 with Pool(4) as p:
  for i0 in range(0,4000,500):
   a=p.map(run,range(i0,i0+500));print(i0,max(a),flush=True)
