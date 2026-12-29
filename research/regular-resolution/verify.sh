#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
check_module() {
  echo "Checking $1"
  lean -j2 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
check_module Model
status=0
for mod in Laws Minimality Upper Lower Scan; do check_module "$mod" || status=1; done
test "$status" = 0
for mod in Bounds Solution Challenge; do check_module "$mod"; done
for mod in Model Laws Minimality Upper Lower Scan Bounds Solution Challenge; do leanchecker -v "$mod"; done
