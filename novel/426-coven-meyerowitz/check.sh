#!/usr/bin/env bash
# Independent rebuild of the pinned T2 closure; no donor code is vendored.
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
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c SHA256SUMS.bridges
shasum -a 256 -c SHA256SUMS.completion
# Remove project-built modules; never reuse an authored donor olean.
rm -rf .lake/build
mkdir -p .lake/build/lib/lean
lake env lean --version
for m in StripeCollapse BooleanStripes PeriodicDescent PeriodicFactorization \
  MatrixCollapse FiberMass PeriodicMatrixCollapse PhaseTilings \
  PhaseIsolation ResidueGrading RelativeCyclotomic RamifiedCyclotomic \
  PrimeCharacter CyclicEvaluation FourierPeriod SpectralIdentities \
  CyclicFiberEvaluation CoprimeTilingFibers PeriodicPhaseReduction FiberProductBoolean \
  PrimeDirectionArithmetic CanonicalMaskPolynomial PrimaryAllocation \
  DephasedMasks ActualTilingSpectra CommonComplementLift T2Induction \
  ActualPrimeReduction ActualIntegerReduction CyclicT2Completion \
  IntegerTilingPeriodicity IntegerCyclicReduction IntegerSetNormalization \
  IntegerT2Completion FullCovenMeyerowitz
do
  echo "REBUILD $m"
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
lake env lean BridgeAudit.lean
lake env lean -o .lake/build/lib/lean/CMFinalCyclicColdProbe.olean CMFinalCyclicColdProbe.lean
lake env lean CompletionAudit.lean
# Only copy our own new modules into the ephemeral donor build directory.
cp "$here/AtlasUniqueCover.lean" "$here/Atlas426.lean" .
lake env lean -o .lake/build/lib/lean/AtlasUniqueCover.olean AtlasUniqueCover.lean 2>&1 | tee atlas-cover.log
lake env lean -o .lake/build/lib/lean/Atlas426.olean Atlas426.lean 2>&1 | tee atlas-endpoint.log
# Test a prescribed finite patch, its sharpness family and the Atlas corollary.
for m in IntegerWindow WindowLower Atlas404 Sharp; do
  cp "$here/$m.lean" .
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 -O "$here/check_window.py"
python3 - <<'PY'
import re
from pathlib import Path
allowed = {"propext", "Classical.choice", "Quot.sound"}
cover = ["uniqueCover_sum", "convolution_nonempty", "convolution_boolean",
         "convolution_uniqueCover", "uniqueCover_iff_convolution",
         "singleton_uniqueCover", "empty_not_uniqueCover"]
endpoint = ["exact_atlas426", "exact_atlas426_of_cover"]
window = ["rational_extension", "boolean_rigidity", "unique_patch_extension",
          "tiling_iff_patch", "linear_test", "simultaneous", "linear_test_sharp"]
lower = ["tileable", "local_pairs", "quadratic_obstruction"]
atlas = ["finite_window_T2", "atlas404"]
sharp = ["mass_identity", "multiplicity_iff", "common_iff", "common_sharp", "atlas404_indexed"]
for file, decl in ([("atlas-cover.log", "Atlas426." + d) for d in cover] +
                   [("atlas-endpoint.log", "Atlas426." + d) for d in endpoint] +
                   [("IntegerWindow.log", "Atlas426.Window." + d) for d in window] +
                   [("WindowLower.log", "Atlas426.WindowLower." + d) for d in lower] +
                   [("Sharp.log", "Atlas426.Window." + d) for d in sharp] +
                   [("Atlas404.log", "Atlas426.Window." + d) for d in atlas]):
    s = Path(file).read_text()
    m = re.search(r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", s)
    assert m, f"missing axiom report: {decl}"
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    assert axs <= allowed, (decl, axs)
    assert "declaration uses 'sorry'" not in s
    print(f"PASS {decl}: {sorted(axs)}")
PY
git -C "$donor" diff --exit-code
git -C "$donor" diff --cached --exit-code
echo "ATLAS426_EXACT_REPLAY_PASS donor=$pin"
