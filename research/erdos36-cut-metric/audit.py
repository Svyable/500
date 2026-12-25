from pathlib import Path
import re
src=Path("CutMetric.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+",src,re.M): raise SystemExit("admission")
log=Path("audit.log").read_text()
names=re.findall(r"^#print axioms (.+)$",src,re.M)
if len(names)!=19: raise SystemExit("audit declaration count")
for n in names:
    h=re.findall(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    z="'"+n+"' does not depend on any axioms" in log
    if len(h)+int(z)!=1: raise SystemExit("missing or duplicate "+n)
    ax={t.strip() for t in h[0].split(",") if t.strip()} if h else set()
    if not ax<={"propext","Classical.choice","Quot.sound"}: raise SystemExit(str(ax))
    print("AXIOM AUDIT PASS",n,sorted(ax))
