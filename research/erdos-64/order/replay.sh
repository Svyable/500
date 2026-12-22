set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case "${1:-}" in
  blocks|levi) name=$1 ;;
  *) echo "usage: bash replay.sh blocks|levi"; exit 2 ;;
esac
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
flags=(-fopenmp -std=c++17 -Wall -Wextra -Werror -O3 -march=native)
"${CXX:-g++}" "${flags[@]}" -DDELETE_16 "$name.cpp" -o "$tmp/control"
"$tmp/control" | tee "$tmp/test"
grep -Eq 'solutions=64$|^check 19 1 1897 64$' "$tmp/test"
"${CXX:-g++}" "${flags[@]}" "$name.cpp" -o "$tmp/check"
"$tmp/check" | tee "$tmp/output"
diff -u "$name.expected" "$tmp/output"
