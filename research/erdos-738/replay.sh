#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
git -C "$work" init -q
git -C "$work" fetch --depth 1 https://github.com/RaphaelSteiner21/gyarfas-sumner.git 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104
git -C "$work" checkout --detach FETCH_HEAD
cd "$work"
lake exe cache get
lake build Solution
{
  echo 'import Solution'
  cat "$here/Compactness.lean"
  cat <<'LEAN'

theorem Erdos738.erdos_738 : ∀ {V : Type} (G : SimpleGraph V),
    G.chromaticNumber = ⊤ → G.CliqueFree 3 →
    ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree → T.IsIndContained G :=
  erdos738_bridge @GS.gyarfas_sumner

#print axioms Erdos738.erdos_738
LEAN
} > Erdos738Replay.lean
lake env lean -DwarningAsError=true Erdos738Replay.lean | tee audit.log
grep -Fx "'Erdos738.erdos_738' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
