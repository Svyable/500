#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
curl -fsSL --retry 3 --max-time 90 'https://raw.githubusercontent.com/Svyable/erdos-30/77d6d20523c38dead9fc68c2f4779188ca44952a/research/sidon-lag-rigidity/SignedLagRigidity.lean' -o SignedLagRigidity.lean
printf '%s  %s\n' '2adb02f5fb61c251ef0104ccd4da10d51e4013df8f278c400627962560bf6a16' 'SignedLagRigidity.lean' | sha256sum -c -
