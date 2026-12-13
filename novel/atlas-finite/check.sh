#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
ulimit -s 65536
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version | grep -F 'version 4.36.0'
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' -- *.lean; then exit 1; fi
mods=()
compile() {
  local name=$1
  mods+=("$name")
  lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean" | tee "$out/$name.log"
}
compile Rectangle
compile Shortening
compile Trifference
compile Witness31
compile Cyclic12
compile Heilbronn11
compile Tilings
compile Hadamard
compile Runner
compile Folding
compile Rota
compile SquarePeg
compile HotSpots
compile NineInput
compile RotaMarks
python3 check_marks.py
python3 -B check_units.py
compile ThreeCuts
compile RotaUnits
python3 - "$out" <<'PY'
import pathlib, re, sys
logs = "\n".join(p.read_text() for p in pathlib.Path(sys.argv[1]).glob("*.log"))
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logs):
    extra = set(deps.replace(" ", "").replace("\n","").split(",")) - allowed
    if extra:
        raise SystemExit(f"{name}: unexpected dependencies {extra}")
    found.add(name)
found.update(re.findall(r"'([^']+)' does not depend on any axioms", logs))
required = {"Atlas.Tri." + n for n in ("weight40","synchronize","upper11","upper12","lower31")}
required.update(["Atlas.Plane.double","Atlas.Plane.no_cyclic12"])
required.update(["Atlas.Heilbronn.square11","Atlas.Heilbronn.minimum","Atlas.Heilbronn.critical","Atlas.Heilbronn.spectrum"])
required.update(["Atlas.Tiling.odd_double","Atlas.Tiling.dyadic"])
required.update(["Atlas.Hadamard.four_rows","Atlas.Hadamard.obstruction2676"])
required.update(["Atlas.Runner.pair_time","Atlas.Runner.finite_search"])
required.update(["Atlas.Folding.fold_eq","Atlas.Folding.fold_seed","Atlas.Folding.tower","Atlas.Folding.eleven","Atlas.Folding.odd_barrier","Atlas.Folding.seven","Atlas.Folding.all_powers"])
required.update(["Atlas.Rota.repair","Atlas.Rota.six"])
required.update(["Atlas.Peg.sharp_bound","Atlas.Peg.sharp_example","Atlas.Peg.dichotomy","Atlas.Peg.noncollapse"])
required.update(["Atlas.HotSpots.alternatives","Atlas.HotSpots.entire_family"])
required.update(["Atlas.Tri.from_exclusion","Atlas.Tri.eleven_of_exclusion","Atlas.Tri.twelve_of_exclusion"])
required.update(["Atlas.Rota.Marks.repeated_root","Atlas.Rota.Marks.rigid","Atlas.Rota.Marks.nonvanishing","Atlas.Rota.Marks.witness","Atlas.Rota.Marks.uniform","Atlas.Rota.Marks.normalize","Atlas.Rota.Marks.uniform_p"])
required.update(["Atlas.Tri.four","Atlas.Tri.light_heavy_light","Atlas.Tri.split40","Atlas.Tri.seed13"])
required.update(["Atlas.Rota.Units.two","Atlas.Rota.Units.three"])
if required - found:
    raise SystemExit(f"Missing audit output: {required-found}")
pathlib.Path(sys.argv[1],"targets.txt").write_text(" ".join(sorted(required))+"\n")
print(f"Audited {len(found)} declarations")
PY
bin="$(lean --print-prefix)/bin"
for name in "${mods[@]}"; do
  echo "Replaying $name"
  "$bin/leanchecker" "$name"
done
echo 'Kernel replay passed'
read -r -a targets < "$out/targets.txt"
"$bin/leanexport" "${mods[@]}" -- "${targets[@]}" > "$out/deps.jsonl"
test -s "$out/deps.jsonl"
"$bin/leanchecker" --from-export "$out/deps.jsonl"
"$bin/lean4lean" --import "$out/deps.jsonl"
echo 'Lean4Lean replay passed'
