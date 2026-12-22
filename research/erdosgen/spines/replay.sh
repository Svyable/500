#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for m in BookShadow PrefixSeam MultiplicativeCapacity; do
  lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean" | tee "$tmp/$m.log"
  if grep -E 'sorryAx|axioms:.*[^,: ]' "$tmp/$m.log" | grep -vE 'axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 1; fi
  LEAN_PATH="$tmp" leanchecker -v "$m"
done
python3 -O zip_lift.py
