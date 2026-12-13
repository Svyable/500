#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
for file in *.lean; do
  lean -DwarningAsError=true "$file"
done
