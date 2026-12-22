#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d"
if grep -En '\b(sorry|admit|axiom|constant|native_decide|sorryAx|unsafe|implemented_by)\b' Pendant.lean; then exit 1; fi
lean -DwarningAsError=true -o "$d/Pendant.olean" Pendant.lean | tee "$d/log"
grep -Fxq "'Pendant.pendantCompletion' depends on axioms: [propext, Classical.choice, Quot.sound]" "$d/log"
grep -Fxq "'Pendant.necessary' depends on axioms: [propext, Quot.sound]" "$d/log"
leanchecker --verbose Pendant
sed 's/then x+w x else/then x+w x+1 else/' Pendant.lean > "$d/Broken.lean"
if lean --root="$d" "$d/Broken.lean" > "$d/failure" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$d/failure"
echo 'Shifted arm rejected'
