from pathlib import Path
p=Path(__file__).resolve().parent/'DisjointGolombRulersRefutation'
g=p/'CertifiedHalf'
g.mkdir(exist_ok=True)
cases=[(0,52),(0,53),(0,54),(11,55),(11,56),(11,57),(11,60)]
def prefix(mod):
 return 'import DisjointGolombRulersRefutation.PacketCompose\n'+mod+'\nopen DisjointGolombRulersRefutation.Core\nnamespace DisjointGolombRulersRefutation\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
def combine(f, names):
 n=len(names); pr=f'rangeEnd {f} {n+1}'
 for i in range(n,0,-1):
  pr=f'rangeStep (f := {f}) (n := {n-i}) (s := {i}) {names[i-1]} ({pr})'
 return pr
for m,L in cases:
 tag=f'M{m}L{L}'
 half = (m,L)==(11,60)
 gn=[]
 for g1 in range(1,2*L-102+1):
  sn=f'{tag}G{g1}'
  gn.append(sn)
  body=prefix('')
  pn=[]
  for g9 in range(1,2*L-101-g1+1):
   name=f'{sn}H{g9}'
   pn.append(name + ('_half' if half else ''))
   if half and g1 >= g9:
    body+=f'theorem {name}_half : (if {g1} < {g9} then check10ForLg1g9 {m} {L} {g1} {g9} else true) = true := by rfl\n'
    continue
   rb=min(6*L-300-3*(g1+g9),3*(L-g9-g1)-91)
   if L<=g1+g9 or 6*L-300<3*(g1+g9)+2 or rb<2 or g1==g9 or 31>L-g1-g9 or (m>=10 and (g1+m-10 in [2,3,59,60] or L-g9+m-10 in [2,3,59,60])):
    body+=f'theorem {name} : check10ForLg1g9 {m} {L} {g1} {g9} = true := by decide +kernel\n'
    if half: body+=f'theorem {name}_half : (if {g1} < {g9} then check10ForLg1g9 {m} {L} {g1} {g9} else true) = true := by exact {name}\n'
    continue
   fn=f'(check10ForLg1g9g2 {m} {L} {g1} {g9})'
   ns=[]
   for g2 in range(1,rb):
    nm=f'{name}J{g2}'
    ns.append(nm)
    body+=f'private theorem {nm} : {fn} {g2} = true := by decide +kernel\n'
   body+=f'theorem {name} : check10ForLg1g9 {m} {L} {g1} {g9} = true := by\n  change allRangeGo {rb-1} 1 {fn} = true\n  exact {combine(fn,ns)}\n'
   if half: body+=f'theorem {name}_half : (if {g1} < {g9} then check10ForLg1g9 {m} {L} {g1} {g9} else true) = true := by exact {name}\n'
  f=f'(check10ForLg1g9 {m} {L} {g1})' if not half else f'(fun g9 => if {g1} < g9 then check10ForLg1g9 {m} {L} {g1} g9 else true)'
  body+=f'theorem {sn}_ok : allRange 1 {2*L-101-g1} {f} = true := by\n  change allRangeGo {2*L-101-g1} 1 {f} = true\n  exact {combine(f,pn)}\n#print axioms {sn}_ok\nend DisjointGolombRulersRefutation\n'
  (g/f'{sn}.lean').write_text(body)
 body=prefix(('import DisjointGolombRulersRefutation.Witness57Half\n' if half else 'import DisjointGolombRulersRefutation.Cert57\n')+'\n'.join(f'import DisjointGolombRulersRefutation.CertifiedHalf.{sn}' for sn in gn))
 f=f'(fun g1 => allRange 1 ({2*L} - 101 - g1) (check10ForLg1g9 {m} {L} g1))'
 # Use original 2*L in the target: numerals are definitionally equal.
 f=f'(fun g1 => allRange 1 (2 * {L} - 101 - g1) (check10ForLg1g9 {m} {L} g1))' if not half else f'(fun g1 => allRange 1 (2 * {L} - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 {m} {L} g1 g9 else true))'
 check='checkPairHalf' if half else 'checkPair'
 body+=f'theorem {tag}_ok : {check} {m} {L} = true := by\n  change allRangeGo {2*L-102} 1 {f} = true\n  exact {combine(f,[sn+"_ok" for sn in gn])}\n#print axioms {tag}_ok\nend DisjointGolombRulersRefutation\n'
 (g/f'{tag}.lean').write_text(body)
print('generated',len(list(g.glob('*.lean'))),'modules')
