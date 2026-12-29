#!/usr/bin/env bash
set -euo pipefail
lake exe cache get $(grep -h '^import Mathlib\.' *.lean | sed 's/^import //' | sort -u)
lake env bash verify.sh
