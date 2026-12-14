#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
curl -fsSL --retry 4 https://zenodo.org/api/records/25136973/files/Trifferences_Lean.zip/content -o donor.zip
echo "a94f80dfbc8a837392f8efe4ea1e7fff3dedc05fd219a20700dbea973bc2bee7  donor.zip" | sha256sum -c -
unzip -q donor.zip
cd TrifferentCodes_Lean
lean --version
lake exe cache get $(awk '/^import /{print $2}' TrifferentCodes/Imports.lean)
lake build TrifferentCodes.Functional
lake env lean -DwarningAsError=true "$here/BaseGap.lean" | tee "$tmp/audit"
for t in density_gap break_base base_lt; do
  grep -Fxq "'Atlas399.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
