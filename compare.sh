#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json, sys
with open("comparator.json") as f:
    config = json.load(f)
config["external_kernels"] = {"con-ron": [sys.argv[2] + "/bin/con-ron"]}
with open(sys.argv[1], "w") as out:
    json.dump(config, out)
PY
lake comparator --config "$config"
