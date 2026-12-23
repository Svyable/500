"""Independent integer check of the finite range in Granville–Ramaré §7."""
from bisect import bisect_right
from math import isqrt


def primes():
    for p in range(3, 160, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def powers(p, stop):
    q = p
    while q < 2 * stop:
        yield q
        q *= p


def cover(stop):
    tables = {p: list(powers(p, stop)) for p in primes()}
    x = 787
    while x < stop:
        best = (0,)
        for p, table in tables.items():
            # Find the two largest powers with a carry at the left endpoint.
            # A smaller q cannot improve on a run of length at least q/2.
            j = bisect_right(table, 2 * x)
            while j and table[j-1] > 2 * best[0] and 2 * (x % table[j-1]) < table[j-1]:
                j -= 1
            i = j - 1
            while i > 0 and table[i-1] > 2 * best[0] and 2 * (x % table[i-1]) < table[i-1]:
                i -= 1
            if i > 0 and table[i-1] > 2 * best[0]:
                best = max(best, (table[i-1] - x % table[i-1], p, i, j))
        if not best[0]:
            raise ValueError(f"No witness at {x}")
        width, p, i, j = best
        y = min(x + width, stop)
        yield x, y, p, i, j
        x = y


def verify(rows, stop):
    cursor = 787
    count = 0
    for x, y, p, i, j in rows:
        if not (x == cursor < y <= stop and 3 <= p and p % 2 and 1 <= i < j):
            raise ValueError("invalid coverage or witness")
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise ValueError("composite base")
        for q in (p**i, p**j):
            # floor(2n/q) is odd and constant throughout [x,y).
            a = 2 * x // q
            if a % 2 != 1 or a != 2 * (y - 1) // q:
                raise ValueError("carry lost")
        cursor = y
        count += 1
    if cursor != stop:
        raise ValueError("missing suffix")
    return count


if __name__ == "__main__":
    for bound in (2082, 2**1617):
        print(verify(cover(bound), bound), "intervals verified")
