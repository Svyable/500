from pathlib import Path
import re
src=Path("FiberTariff.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+",src,re.M):
    raise SystemExit("admission or custom axiom token")
log=Path("audit.log").read_text()
allowed={"propext","Classical.choice","Quot.sound"}
for name in ["demand_le_heavy","weighted_scale_surplus","collision_energy_eq_pairs","surplus_excludes_uniform_cap","unit_tariff","all_threshold_surplus","repeated_threshold_falsifier","capped_weighted_surplus","high_threshold_zero_demand","unit_tariff_sharp"]:
    entries=re.findall(r"'"+re.escape("Svyable.FiberTariff."+name)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    if len(entries)!=1: raise SystemExit("missing/duplicate audit "+name)
    axioms={a.strip() for a in entries[0].split(",") if a.strip()}
    if not axioms<=allowed: raise SystemExit("unexpected axioms "+repr(axioms-allowed))
    print("AXIOM AUDIT PASS",name,sorted(axioms))
print("ALL MULTISCALE FIBER AUDITS PASS")
