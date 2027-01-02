#!/bin/sh
# Warning-fatal build, transitive axiom audit, export-based kernel replay.
set -eu
lake exe cache get
lake build -R Cutgeo
lake env lean Audit.lean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
lines = [l for l in Path('audit.log').read_text().splitlines() if l.strip()]
if len(lines) != len([l for l in Path("Audit.lean").read_text().splitlines() if l.startswith("#print")]):
    raise SystemExit('Missing audit lines: %d' % len(lines))
ok = {'propext', 'Classical.choice', 'Quot.sound'}
for line in lines:
    if 'depends on axioms: [' not in line or not set(line.split('[')[1].strip(']').split(', ')) <= ok:
        raise SystemExit(line)
PY
DECLS=$(sed -n 's/^#print axioms //p' Audit.lean)
BIN=$(dirname "$(elan which lean)")
lake env "$BIN/leanexport" Cutgeo -- $DECLS > export.ndjson
sha256sum export.ndjson
"$BIN/leanchecker" --from-export export.ndjson
"$BIN/leanchecker-paranoid" --from-export export.ndjson
rm -f export.ndjson
