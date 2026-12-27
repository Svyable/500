import sys, itertools, time
from sat934 import build
from pysat.solvers import Solver
def make_extra(n,case,nofar=False):
  def extra(pool,A):
      cl=[]; V=range(n)
      if case=='g3':
          return [[A(1,2)]]
      for x,y,z in itertools.combinations(V,3):
          cl.append([-A(x,y),-A(y,z),-A(x,z)])
      def no4():
          for w,x,y,z in itertools.permutations(V,4):
              if w==min(w,x,y,z) and x<z:
                  cl.append([-A(w,x),-A(x,y),-A(y,z),-A(z,w)])
      def no5():
          for c in itertools.permutations(V,5):
              if c[0]==min(c) and c[1]<c[4]:
                  cl.append([-A(c[i],c[(i+1)%5]) for i in range(5)])
      if case=='g4':
          cl+=[[A(1,4)],[A(2,4)]]
      elif case=='g5':
          no4(); cl+=[[A(1,4)],[A(2,6)],[A(4,6)]]
      elif case=='g6c':
          no4(); no5(); cl+=[[A(4,10)],[A(6,10)]]
      elif case=='g7':
          no4(); no5()
          T=lambda x,a,y: pool.id(('T',x,a,y))
          for x,y in itertools.combinations(V,2):
              for a in V:
                  if a in (x,y): continue
                  for b in V:
                      if b in (x,y,a): continue
                      cl.append([-A(x,a),-A(a,b),-A(b,y),T(x,a,y)])
              al=[a for a in V if a not in (x,y)]
              for a1,a2 in itertools.combinations(al,2):
                  cl.append([-T(x,a1,y),-T(x,a2,y)])
      elif case=='g6':
          no4(); no5()
      return cl

  return extra
