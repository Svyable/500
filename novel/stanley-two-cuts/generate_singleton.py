"""Emit the solve5 through solve21 block of Singleton.lean to stdout."""
from itertools import combinations,combinations_with_replacement
def cert(n):
 B=min(8,(n-1)//2)
 P=list(combinations(range(1,B+1),2))
 print(f'theorem solve{n} {{d : Table}} (h : Kernel {n} {B} d)')
 if n==15:
  print('    {t u : Table} {m r : Int} (ht : Packing t m r) (hu : Packing u m r)')
  print('    (diff : ∀ i j, i < j → d i j = t i j - u i j)')
 if n in (17,18):
  print(f'    {{t u : Table}} {{a b c r : Int}} (ht : Eight {n} t a b c r) (hu : Eight {n} u a b c r)')
  print('    (diff : ∀ i j, i < j → d i j = t i j - u i j)')
 print('    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ '+str(B)+') : d i j = 0 := by')
 for b in range(2,B+1):
  print(f'  have m{b} := h.mass {b}')
  print(f'  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m{b}')
 for a,b,c in combinations_with_replacement(range(1,n),3):
  if a+b+c!=n or a>=b and b>=B or b>B:continue
  if 2*c>n:
   eq=f'h.split {a} {b} (by decide) (by decide) (by decide)'
   sim=['Nat.reduceAdd']
   if a+b>B:sim.extend([f'h.absent {i} {a+b} (by decide)' for i in {a,b}])
   if a==b:sim.append('h.diag')
  else:
   eq=f'h.rim {a} {b} {c} (by decide) (by decide) (by decide) (by decide) (by decide)'
   sim=[]
   if c>B:sim.extend([f'h.absent {i} {c} (by decide)' for i in {a,b}])
   if a==b or b==c:sim.append('h.diag')
  print(f'  have e{a}{b} := {eq}')
  if sim:print(f'  simp only [{", ".join(sim)}] at e{a}{b}')
 if n==15:
  print('  have kill : d 6 7 = 0 := by')
  print('    apply capacity ht hu')
  for a,b in [(5,6),(5,7)]:print(f'    · rw [← diff {a} {b} (by decide)]\n      omega')
  print("    · exact (diff 6 7 (by decide)).symm")
 if n in (17,18):
  print('  have kill : d 7 8 = 0 := by')
  print('    have p := diff 7 8 (by decide)')
  print('    have q := diff 6 7 (by decide)')
  print('    have hq : d 6 7 = '+('-d 7 8' if n==17 else '-2*d 7 8')+' := by omega')
  if n==17:
   for i,j,expr in [(6,8,'0'),(4,6,'d 7 8'),(4,8,'0')]:
    print(f'    have w{i}{j} := diff {i} {j} (by decide)')
    print(f'    have z{i}{j} : d {i} {j} = {expr} := by omega')
  print('    by_cases pos : 0 < d 7 8')
  print(f'    · exact False.elim (positive{n} ht hu (d 7 8) pos'+' (by omega)'*(5 if n==17 else 2)+')')
  print('    by_cases neg : d 7 8 < 0')
  print(f'    · exact False.elim (positive{n} hu ht (-d 7 8) (by omega)'+' (by omega)'*(5 if n==17 else 2)+')')
  print('    omega')
 for a,b in P:print(f'  have z{a}{b} : d {a} {b} = 0 := by omega')

 for v,ns in [('i',range(1,B)),('j',range(2,B+1))]:
  print('  have '+v+'vals : '+' ∨ '.join(f'{v} = {k}' for k in ns)+' := by omega')
 print('  rcases ivals with '+' | '.join(['rfl']*(B-1)))
 print('  all_goals rcases jvals with '+' | '.join(['rfl']*(B-1)))
 print('  all_goals first | assumption | contradiction | omega')
for n in range(5,22): cert(n)
