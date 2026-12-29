#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
for mod in Model Laws Minimality Upper Lower Scan Bounds Solution Challenge; do
  echo "Checking $mod"
  lean -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
for mod in Model Laws Minimality Upper Lower Scan Bounds Solution Challenge; do leanchecker -v "$mod"; done
