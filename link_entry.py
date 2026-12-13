"""Print a two-attribute patch for review once both results have a registered entry."""
from difflib import unified_diff
from pathlib import Path
import re
import sys

if len(sys.argv) != 3:
    raise SystemExit("usage: python link_entry.py FC_CHECKOUT REGISTERED_URL")
root, url = sys.argv[1:]
if not re.fullmatch(r"https://palomar-registry\.org/entry\.html\?id=PALOMAR-[0-9]{4}-[0-9]{2}-[0-9]{2}-[0-9]+", url):
    raise SystemExit("Supply the Palomar entry URL. Confirm the registered statements manually.")
path = "FormalConjectures/Wikipedia/RotaBasisConjecture.lean"
before = after = (Path(root) / path).read_text()
for name in ["prime_add_one", "online_prime_add_one"]:
    decl = "theorem rota_basis_conjecture.variants." + name + " "
    needle = "@[category research solved, AMS 5 15]\n" + decl
    if after.count(needle) != 1:
        raise SystemExit("Expected exactly one unlinked variant named " + name)
    replacement = f'@[category research solved, AMS 5 15, formal_proof using lean4 at\n  "{url}"]\n'
    after = after.replace(needle, replacement + decl)
sys.stdout.writelines(unified_diff(before.splitlines(True), after.splitlines(True),
                                   "a/" + path, "b/" + path))
