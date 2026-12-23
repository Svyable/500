from pathlib import Path
import re
source=Path('../kleitman-e21-5')
def adjust(s):
    return s.replace('2097152','67108864').replace('2092585','67058096').replace('4567','50768').replace('K21','K26').replace('e21_5','e26_5').replace('5 ≤ wt','6 ≤ wt').replace('wt z < 5','wt z < 6').replace('0) wz','0) wz')
s=adjust((source/'Base.lean').read_text())
s=re.sub(r'\b21\b','26',s).replace('≤ 24','≤ 29').replace('wt_le_24','wt_le_29').replace('pc_le_21','pc_le_26').replace('weightsP 5','weightsP 6')
s=s.replace('def weightsP : List Nat := [','def weightsP : List Nat := [1,1,1,1,1,')
s=s.replace(' + (Nat.testBit m 20).toNat',' + (Nat.testBit m 20).toNat'+''.join(' + (Nat.testBit m %s).toNat'%i for i in range(21,26))).replace('18,19,20]','18,19,20,21,22,23,24,25]').replace('e 19, e 20]','e 19, e 20, e 21, e 22, e 23, e 24, e 25]').replace('rw [e 20 1','rw [e 25 1, e 24 1, e 23 1, e 22 1, e 21 1, e 20 1').replace('show Nat.testBit 7 20', ''.join('show Nat.testBit 7 %s = false from rfl,\n    '%i for i in range(21,26))+'show Nat.testBit 7 20')
Path('Base26.lean').write_text(s)
s=adjust((source/'Packing.lean').read_text()).replace('import Base','import Base26').replace('x == 25 || x == 120','x == 11 || x == 57 || x == 248').replace('7) < 5','7) < 6')
Path('Packing26.lean').write_text(s)
s=(source/'trace.py').read_text().replace('21.txt','26.txt').replace('range(20)','range(25)').replace('1,3,25,120','1,3,11,57,248')
Path('trace26.py').write_text(s)
s=adjust((source/'generate.py').read_text()).replace('from trace import','from trace26 import').replace('21.txt','26.txt').replace('1,3,25,120','1,3,11,57,248').replace('import Packing','import Packing26')
s=s.replace('4093','65521').replace('16384','262144').replace('8191','262143').replace('2097151','67108863').replace('>>> 42','>>> 52').replace('>>> 45','>>> 55').replace('<<42','<<52').replace('<<45','<<55')
s=re.sub(r'\b21\b','26',s)
s=s.replace('((rfl|rfl)|rfl)|rfl','(((rfl|rfl)|rfl)|rfl)|rfl').replace('exclude25 sh no ex','exclude11 sh no ex\n  · exact exclude57 sh no ex').replace('exclude120 sh','exclude248 sh')
i=s.index("        print('def '+name")
j=s.index("    print('''def label",i)
s=s[:i]+'''        def tree(l,r):
            if r-l==1:return nat(values[l*256:r*256],18)
            mid=(l+r)//2
            return '(if x < '+str(256*mid)+' then '+tree(l,mid)+' else '+tree(mid,r)+')'
        print('def '+name+' (x : Nat) : Nat :=\\n  let t := '+tree(0,(len(values)+255)//256),file=f)
        print('  (t >>> (18 * (x % 256))) &&& 262143',file=f)
'''+s[j:]
s=s.replace('step=96','step=192')
s=s.replace('    for d in range(262144):','    for attempt in range(262144):\n        d=(i*123457+attempt*7919)%262144')
Path('generate26.py').write_text(s)
