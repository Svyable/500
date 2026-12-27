from pathlib import Path
import re
source = Path("BoundarySignature.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+", source, re.M):
    raise SystemExit("admission or custom axiom")
log = Path("audit.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("sameSignature_iff_exists_perm", "colorable_union_iff", "glue_subsingleton",
             "two_point_signature_falsifier", "two_point_no_permutation"):
    full = "Svyable.BoundarySignature." + name
    hits = re.findall(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    none = ("'" + full + "' does not depend on any axioms") in log
    if len(hits) + int(none) != 1:
        raise SystemExit("missing/duplicate " + full)
    axioms = {x.strip() for x in hits[0].split(",") if x.strip()} if hits else set()
    if not axioms <= allowed:
        raise SystemExit("unexpected " + str(axioms - allowed))
    print("AXIOM AUDIT PASS", full, sorted(axioms))
