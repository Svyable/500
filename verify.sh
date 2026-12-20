#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' Solution.lean; then exit 1; fi
python3 four_check.py
lake build
lake env leanchecker --verbose Solution
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
readarray -t names < <(python3 -c 'import json;print(*json.load(open("comparator.json"))["theorem_names"],sep="\n")')
lake env leanexport Solution -- "${names[@]}" > "$work/proof.ndjson"
con-ron --verified "$work/proof.ndjson"
lake comparator
