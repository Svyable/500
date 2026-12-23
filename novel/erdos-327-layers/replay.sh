#!/usr/bin/env bash
set -euo pipefail
mkdir -p checked
export LEAN_PATH=$PWD/checked
run_unit() {
  local mod=$1
  /usr/bin/time -f "$mod wall %e s, peak RSS %M KiB" lean -j1 -s 65536 -DwarningAsError=true -o "checked/$mod.olean" "$mod.lean"
}
export -f run_unit
for mod in Basic Bridge LayerSlot; do run_unit "$mod"; done
for list in leaves joins; do
  xargs -n1 -P2 bash -ec 'run_unit "$1"' -- < "$list$1"
done
tar --zstd -cf "batch-$1.tar.zst" -C checked --files-from=<(cat "leaves$1" "joins$1" | sed 's/$/.olean/')
