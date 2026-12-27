#!/bin/bash
# usage: CADICAL=/path/cadical DRATTRIM=/path/drat-trim ./prove.sh 32 g7
# writes cnf/<n>_<case>.cnf, solves with CaDiCaL emitting a binary DRAT proof, checks it with drat-trim.
set -e
n=$1; c=$2; C=${CADICAL:-cadical}; T=${DRATTRIM:-drat-trim}
cd "$(dirname "$0")"; mkdir -p cnf
[ -f cnf/${n}_$c.cnf ] || python3 dump.py $n $c
S=$(date +%s); set +e; $C -q --binary=true cnf/${n}_$c.cnf cnf/${n}_$c.drat > cnf/${n}_$c.solve; r=$?; set -e
echo "solve exit $r (20 = UNSAT) elapsed $(( $(date +%s)-S ))s"
S=$(date +%s); $T cnf/${n}_$c.cnf cnf/${n}_$c.drat -t 100000 | grep -E '^s |verification time'
echo "check elapsed $(( $(date +%s)-S ))s"
