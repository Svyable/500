#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version | grep -F 'version 4.36.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -O check.py > "$work/results"
python3 tail.py >> "$work/results"
diff -u results.txt "$work/results"
cp -r data group.py "$work/"
(cd "$work" && python3 group.py)
cmp Upper.lean "$work/Upper.lean"
cp Lower.lean Compression.lean Blocks.lean Upper.lean E19.lean Witness.lean Tail.lean F16.lean F17.lean F18.lean Five.lean "$work/"
cd "$work"
for module in Lower Compression Blocks Upper E19 Tail Witness F16 F17 F18 Five; do
  lean -j1 -DElab.async=false -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
for name in Kleitman.all_lines Kleitman.core19 EK19.upper19 EK19.e19 Kleitman.margins Kleitman.witness Kleitman.short_witness EK19.e16 EK19.e17 EK19.e18; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ./*.log
done
