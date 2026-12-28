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


for file in ["SignedLagRigidity.lean","SidonFiberClient.lean"]:
    src=Path(file).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+",src,re.M):
        raise SystemExit("admission/custom axiom token in "+file)
for namespace,names in [("SidonLagSplit",["three_lag_mirror","pair_determines_marks","same_unique","opposite_swap","pair_magnitudes","global_mirror_rigidity","pair_determines_center","pair_determines_lag_signature","quartet_lags_at_mirror","finset_rigidity","quartet_pair_determines","hpair"]),
                       ("Svyable.SidonFiberClient",["positive_lag_fiber_cap","sidon_multiscale_tariff","sidon_threshold_five_zero","repeated_signature_quartet","repeated_records_le_four","repeated_signature_pair_budget","sidon_sparse_collision_energy","sidon_pair_multiscale_tariff"])]:
    for name in names:
        full=namespace+"."+name
        entries=re.findall(r"'"+re.escape(full)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if len(entries)!=1: raise SystemExit("missing/duplicate audit "+full)
        axioms={a.strip() for a in entries[0].split(",") if a.strip()}
        if not axioms<=allowed: raise SystemExit("unexpected axioms "+repr(axioms-allowed))
        print("AXIOM AUDIT PASS",full,sorted(axioms))
print("ALL SIDON CLIENT AUDITS PASS")
