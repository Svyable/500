#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prefix="$(lean --print-prefix)"
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool"
done
config="$(mktemp)"
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json,sys
from pathlib import Path
config=json.loads(Path("comparator-kleitman-e16-5.json").read_text())
if "external_kernels" in config:
    raise RuntimeError("external_kernels is not a submitter config field")
config.pop("enable_nanoda",None)
config["external_kernels"]={"nanoda":[sys.argv[2]+"/bin/nanoda_bin"],"con-ron":[sys.argv[2]+"/bin/con-ron","--jobs=2"]}
Path(sys.argv[1]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
