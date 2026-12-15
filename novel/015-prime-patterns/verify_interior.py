"""Exact deletion count and best single-window fraction within the outer set."""
from pathlib import Path

from check import require, sieve
from verify_frontier import reconstruct, validate, WIDTH


def main():
    H = reconstruct([tuple(map(int, line.split())) for line in Path('sieve.txt').read_text().splitlines()])
    primes = sieve(WIDTH)
    validate(H, primes)
    core = [h-3236 for h in H if 3237 <= h <= 130809]
    require(len(core) == 12173 and (core[0], core[-1]) == (1, 127573), 'inner pattern')
    cap = [0]*(WIDTH+1)
    for p in primes:
        cap[p] = 1
    for i in range(1, WIDTH+1):
        cap[i] += cap[i-1]
    cap[0] = cap[1] = 1
    require(cap[127573] == 11944, 'inner prime count')

    # Any nonempty window can shrink to its first and last offset.
    # If the best packing increases by one, delete the current offset.
    d = [0]
    kept = []
    for j, last in enumerate(H):
        best = d[-1]
        for i in range(j+1):
            length = last-H[i]+1
            size = j-i+1
            excess = size-cap[length]
            if excess > 0 and 12173*excess > 229*size:
                raise ValueError('better window fraction')
            if d[i]+excess > best:
                best = d[i]+excess
        if best == d[-1]:
            kept.append(last)
        d.append(best)
    require(d[-1] == len(H)-len(kept) == 229, 'optimal deletion count')
    # Check legality independently of the dynamic program.
    for j, last in enumerate(kept):
        for i in range(j+1):
            if j-i+1 > cap[last-kept[i]+1]:
                raise ValueError('illegal retained subset')
    print('PASS: 12173 offsets, 11944 primes, 229 optimal deletions, 12235 retained')


if __name__ == '__main__':
    main()
