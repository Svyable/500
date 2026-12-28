import re, sys
s=open(sys.argv[1]).read()
groups=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert len(groups)+len(re.findall(r'does not depend on any axioms',s))==int(sys.argv[2]),s
for g in groups:
    assert set(x.strip() for x in g.split(',')) <= {'propext','Classical.choice','Quot.sound'},g
