#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD"
lean --version
lean -DwarningAsError=true -o MirrorAudit.olean MirrorAudit.lean | tee audit.log
python3 - <<'PY'
import pathlib, re
source = pathlib.Path("MirrorAudit.lean").read_text()
expected = re.findall(r"^#print axioms (\w+)$", source, re.M)
lines = pathlib.Path("audit.log").read_text().splitlines()
assert len(lines) == len(set(expected)) == 12
for name, line in zip(expected, lines):
    prefix = "'MirrorAudit." + name + "' "
    assert line.startswith(prefix), line
    report = line[len(prefix):]
    if report == "does not depend on any axioms":
        continue
    result = re.fullmatch(r"depends on axioms: \[(.*)\]", report)
    assert result and set(result[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line
PY
leanchecker -v MirrorAudit
sed 's/z = 96 ∨ z = 97 ∨ z = 112/z = 96 ∨ z = 112/' MirrorAudit.lean > Broken.lean
if lean Broken.lean > negative.log 2>&1; then exit 1; fi
grep 'omega could not prove the goal' negative.log
