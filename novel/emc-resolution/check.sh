#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
git rev-parse HEAD
pin=028de0c3269198abdcb8d6b70db9da5092fbee82
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_NUM_THREADS=2
if [[ -n "${EMC_PREPARED:-}" ]]; then
  cd "$EMC_PREPARED"
else
  curl --retry 3 -fsSL "https://codeload.github.com/wispiANt/lean-proofs/tar.gz/$pin" |
    tar -xz -C "$tmp" --strip-components=1 "lean-proofs-$pin/erdos-matching-three"
  cd "$tmp/erdos-matching-three"
fi
digest=$( (find EMC -name '*.lean'; echo EMC.lean; echo lake-manifest.json; echo lean-toolchain; echo lakefile.toml) |
  LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
test "$digest" = 7f3563de9e8e3d3ba1b925dee518d005be0ed843d05af9708835dd0106ce18e7
echo "EMC source and dependency pins verified at $pin"
lean --version
if grep -rnE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' --include='*.lean' \
    EMC EMC.lean "$here/Resolution.lean" "$here/../emc-two-spares/Spares.lean"; then exit 1; fi
if [[ -z "${EMC_PREPARED:-}" ]]; then
  mapfile -t deps < <(awk '/^public import Mathlib/ {print $3}' EMC/*.lean EMC/*/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${deps[@]}"
  lake build EMC
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$tmp/check:${LEAN_PATH:?}"
export PATH="$(lean --print-prefix)/bin:$PATH"
mkdir "$tmp/check"
cp "$here/Resolution.lean" "$here/../emc-two-spares/Spares.lean" "$tmp/check/"
cd "$tmp/check"
lean -j2 -DwarningAsError=true -o Spares.olean Spares.lean
lean -j2 -DwarningAsError=true -o Resolution.olean Resolution.lean | tee reports
for name in EMC.sharp TwoSpares.{classification,above,unrestricted,full_recovery,exact25,greatest,maximum25}; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" reports
done
leanchecker -v EMC Spares Resolution | tee replay
for name in EMC Spares Resolution; do grep -Fxq "replaying $name" replay; done
echo "All eight axiom reports and module replay passed."
