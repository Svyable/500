"""Independent integer check of all tower seeds in Zaremba.lean.

The proof never calls this script. The optional command-line arguments
select a prime and odd exponent to display one numerator and its digits.
"""
from pathlib import Path
import math
import re
import sys


def fraction(digits):
    a, q = 0, 1
    for digit in reversed(digits):
        a, q = q, digit*q + a
    return a, q


def euclid(q, a):
    while a:
        d, r = divmod(q, a)
        yield d
        q, a = a, r


def check(cond, what):
    if not cond:
        raise ValueError(what)


def inspect(prime, name, last, show):
    source = Path(__file__).with_name("Zaremba.lean").read_text(encoding="utf8")
    table = source.split("private def " + name + "Seed : ℕ → Seed\n")[1].split("  | _")[0]
    seen = set()
    for line in table.splitlines():
        match = re.fullmatch(r"  \| (\d+) => \((\d+),(\d+),\[([\d,]*)\]\)", line)
        check(match, line)
        n, first, end = map(int, match.groups()[:3])
        inner = [int(x) for x in match[4].split(",") if x]
        check(n not in seen, n)
        seen.add(n)
        w = [first] + inner + [end]
        for j in range(3):
            a, q = fraction(w)
            check(q == prime ** (n * 2**j), (prime, n, j))
            check(1 <= a < q and math.gcd(a, q) == 1, (a, q))
            check(list(euclid(q, a)) == w, w)
            check(min(w) >= 1 and max(w) <= 5, w)
            check(2 <= w[0] <= 4 and 2 <= w[-1] <= 4, w)
            if not j and (prime, n) == show:
                print(f"{a}/{q} with {len(w)} digits")
                print(w)
            w = w[:-1] + [w[-1]+1, w[-1]-1] + w[-2::-1]
    check(seen == set(range(1, last+1, 2)), seen)
    print(f"Base {prime}: {len(seen)} odd seeds through {last}. Two additional folds per seed passed.")


if __name__ == "__main__":
    display = tuple(map(int, sys.argv[1:]))
    check(not display or (len(display) == 2 and display[0] in (7, 11)
          and 1 <= display[1] <= {7: 67, 11: 55}[display[0]] and display[1] % 2),
          "usage: python3 replay.py [prime odd_exponent]")
    inspect(7, "seven", 67, display)
    inspect(11, "eleven", 55, display)
