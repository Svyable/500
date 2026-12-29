#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b' *.lean; then exit 1; fi
python3 check.py
check_module() {
  echo "Checking $1"
  lean -j2 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
check_module Model
status=0
for mod in Laws Minimality Upper Lower Scan; do check_module "$mod" || status=1; done
test "$status" = 0
for mod in Bounds Solution Challenge; do check_module "$mod"; done
lean -j2 -DwarningAsError=true Audit.lean | tee audit.log
python3 audit.py
for mod in Model Laws Minimality Upper Lower Scan Bounds Solution Challenge; do leanchecker -v "$mod"; done
