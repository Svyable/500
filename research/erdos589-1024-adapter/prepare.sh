#!/usr/bin/env bash
set -euo pipefail
checkout_source() {
  local path=.lake/sources/$1 repo=$2 sha=$3
  if ! test -d "$path/.git"; then
    git init -q "$path"
    git -C "$path" remote add origin "https://github.com/$repo.git"
  fi
  if ! git -C "$path" cat-file -e "$sha^{commit}" 2>/dev/null; then
    git -C "$path" fetch --depth 1 origin "$sha"
  fi
  git -C "$path" checkout --detach "$sha"
  test "$(git -C "$path" rev-parse HEAD)" = "$sha"
  test -z "$(git -C "$path" status --porcelain)"
  cmp lean-toolchain "$path/lean-toolchain"
}
checkout_source donor GurdjieffTrader/lean-aportes 2da8a33b0fae7b4f896e24e275fbebf557ee4403
checkout_source fc google-deepmind/formal-conjectures 51d7a0b5e7a2eb5d4bfdccd1d7600adb05382079
checkout_source dhj gdahia/DensityHalesJewett 3c6da9d0aadb653d44410ead321f86ca1e2b5b57
checkout_source shelah gdahia/ShelahHalesJewett ff6a03d77a4933514d47e7dac3f5a631493508e3
