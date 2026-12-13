#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|native_decide)\b' LaneF.lean; then
  echo "forbidden token in LaneF.lean" >&2; exit 1
fi
python3 check_laneF.py
python3 -O check_laneF.py
