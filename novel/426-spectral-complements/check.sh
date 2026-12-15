#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
donor="$(cd "${1:?pass a fresh pinned donor checkout}" && pwd)"
pin=46d697305f341e62fa11aa3f5deee20bbf3e4914
test "$(git -C "$donor" rev-parse HEAD)" = "$pin"
git -C "$donor" diff --exit-code
git -C "$donor" diff --cached --exit-code
cd "$donor/formal"
unset LEAN_PATH
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.23.0"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "37df177aaa770670452312393d4e84aaad56e7b6"
git -C .lake/packages/mathlib diff --exit-code
git -C .lake/packages/mathlib diff --cached --exit-code
rm -rf .lake/build
# Full characterization, not only T2; this verifier checks manifests,
# rebuilds all donor modules and requires the guarded axiom reports.
sh verify_characterization.sh
cp "$here/../426-coven-meyerowitz/AtlasUniqueCover.lean" .
cp "$here/AtlasSpectralIndicator.lean" "$here/AtlasSpectral.lean" "$here/AtlasSpectralPeriod.lean" .
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/AtlasUniqueCover.olean AtlasUniqueCover.lean 2>&1 | tee spectral-unique.log
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/AtlasSpectralIndicator.olean AtlasSpectralIndicator.lean 2>&1 | tee spectral-indicator.log
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/AtlasSpectral.olean AtlasSpectral.lean 2>&1 | tee spectral-endpoints.log
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/AtlasSpectralPeriod.olean AtlasSpectralPeriod.lean 2>&1 | tee spectral-period.log
python3 - <<'PY'
import re
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
names=["common_cyclic_primary","common_period","common_cover_spectrum","same_missing_levels","same_standard_complement","cover_standard_at_period","common_spectrum_family_iff","pairwise_common_family_iff","normalize_cover_iff","common_signed_spectrum_iff","common_literal_spectrum_iff","literal_pairwise_global_iff","spectrum_equal_card","sample_same_spectrum"]
old=["uniqueCover_sum","convolution_nonempty","convolution_boolean","convolution_uniqueCover","uniqueCover_iff_convolution","singleton_uniqueCover","empty_not_uniqueCover"]
tests=[("spectral-unique.log","Atlas426."+n) for n in old]+[("spectral-indicator.log","Atlas426.Spectral.indicator_cover")]+[("spectral-endpoints.log","Atlas426.Spectral."+n) for n in names]
period_names=["optimalPeriod_pos","spectral_order_dvd_optimal","optimalPeriod_dvd_iff","primary_dvd_large_period","primary_dvd_period","every_period_multiple","cyclic_complement_periodic","normalized_period_iff","common_cover_at_period","indicator_periodic","support_periodic","literal_common_period_iff","literal_common_optimal_period"]
tests += [("spectral-period.log","Atlas426.Spectral."+n) for n in period_names]
for file,q in tests:
    log=Path(file).read_text()
    if "declaration uses 'sorry'" in log:
        raise SystemExit(f"admission in {file}")
    reports = re.findall(
        r"^'" + re.escape(q) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
        log, re.MULTILINE)
    if len(reports) != 1:
        raise SystemExit(f"expected one axiom report for {q}, found {len(reports)}")
    axs = {x.strip() for x in reports[0].split(",") if x.strip()}
    if not axs <= allowed:
        raise SystemExit(f"unexpected axioms for {q}: {sorted(axs - allowed)}")
    print(f"PASS {q}: {sorted(axs)}")
print("ATLAS426_SPECTRAL_COMPLEMENTS_PASS")
PY
git -C "$donor" diff --exit-code
git -C "$donor" diff --cached --exit-code
