#!/usr/bin/env bash
# Run from a mathlib checkout with the pinned toolchain via lake env bash /path/to/check.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cd "$here"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in Overlap Rate; do
  lean -o "$build/$module.olean" "$module.lean" | tee "$build/$module.log"
  if grep -Eq 'sorryAx|uses .sorry.' "$build/$module.log"; then exit 1; fi
  "${LEAN4LEAN:-lean4lean}" "$module"
done
