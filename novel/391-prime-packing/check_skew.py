"""Independent finite checks for the skew triple. No input to the Lean proofs."""
from math import prod

N = 20


def check_hosts():
    """Compare the exact best deletion fraction on any subset with the longest hook."""
    size = 1 << N
    loss, num, den = bytearray(size), bytearray(size), bytearray([1]) * size
    counts = [0] * 5
    for w in range(1, size):
        hits = w & (w >> 1) & (w >> 3)
        if not hits:
            counts[0] += 1
            continue
        # Every hitting set meets the first triple. Compute the minimum
        # directly, then maximize the ratio over all induced subsets.
        x = hits & -hits
        loss[w] = 1 + min(loss[w ^ x], loss[w ^ (2*x)], loss[w ^ (8*x)])
        a, b = loss[w], w.bit_count()
        bits = w
        while bits:
            y = w ^ (bits & -bits)
            if num[y] * b > a * den[y]:
                a, b = num[y], den[y]
            bits &= bits - 1
        num[w], den[w] = a, b
        # All starts of a run of 5k+2 positions followed by the extra site.
        starts = w & (w >> 1)
        k = 0
        while True:
            for j in range(5*k+2, 5*k+7):
                starts &= w >> j
            if not (starts & (w >> (5*k+8))):
                break
            k += 1
        counts[k+1] += 1
        if a * (5*k+3) != b * (2*k+1):
            raise ValueError((w, a, b, k))
    print(f"All {size-1} nonempty hosts passed. Counts by level including hosts with no triple {counts}")


def check_arithmetic():
    primes = [p for p in range(2, 150) if all(p % i for i in range(2, p))]
    cases = 0
    for j in range(2, len(primes)):
        d = prod(primes[:j])
        k = (primes[j]-3)//5
        for q in range(1, 101):
            for p in range(1, q+1):
                direct = (5*k+3)*p < (2*k+1)*q
                inverse = False
                if 5*p < 2*q:
                    level = 0 if 3*p < q else (3*p-q)//(2*q-5*p)+1
                    inverse = all(d % l == 0 for l in primes if l <= 5*level+2)
                if direct != inverse:
                    raise ValueError((d, p, q, k))
                cases += 1
    print(f"Checked {cases} direct and inverse tolerance comparisons")


if __name__ == "__main__":
    check_hosts()
    check_arithmetic()
