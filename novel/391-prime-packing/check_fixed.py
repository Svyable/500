"""Small independent check of the fixed-triple bounds by exact hitting sets."""
from fractions import Fraction
from math import gcd

N = 14
PRIMES = (2, 3, 5, 7, 11, 13)


def admissible(mask):
    return all(len({i % p for i in range(N) if mask >> i & 1}) < p for p in PRIMES)


def main():
    hosts = [mask for mask in range(1, 1 << N) if admissible(mask)]
    exact = checked = saved = 0
    for a in range(1, N):
        for b in range(1, N-a):
            triple = 1 | 1 << a | 1 << (a+b)
            u, v = a // gcd(a, b), b // gcd(a, b)
            m = 2*u + v
            if m % 3 == 1:
                m = u + 2*v
            c = (m+2) // 3
            cost = [0] * (1 << N)
            for mask in range(1, 1 << N):
                starts = mask & (mask >> a) & (mask >> (a+b))
                if starts:
                    # Every hitting set must meet the leftmost copy.
                    first = starts & -starts
                    cost[mask] = 1 + min(
                        cost[mask ^ (first << offset)] for offset in (0, a, a+b)
                    )
                if m*cost[mask] + (m % 3 == 2) > c*mask.bit_count():
                    raise ValueError((a, b, mask, cost[mask]))
                checked += 1
                saved += int(m % 3 == 2)
            if a % 3 or b % 3 or m % 3 == 0:
                best = max(Fraction(cost[x], x.bit_count()) for x in hosts)
                expected = Fraction(1, 3) if triple in hosts else 0
                if best != expected:
                    raise ValueError((a, b, best, expected))
                exact += 1
    print(f"Checked {checked} pairs, {saved} endpoint savings, "
          f"{len(hosts)} admissible hosts, {exact} exact cases")


if __name__ == "__main__":
    main()
