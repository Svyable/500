"""Exact checker for the two-row wall packet (Atlas 476, lane #6).
Run: python3 -O check_wall.py  (explicit guards)"""
import itertools, os, sys

def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)

def main():
    # Census: balanced f,g (20 each), sign words v (64).
    balanced = [f for f in itertools.product([0, 1], repeat=6)
                if sum(f) == 3]
    check(len(balanced) == 20, "balanced labels")
    # Completion exists iff some p makes wt(v xor f∘p) == 3 (then q is
    # forced up to within-half permutations: 3!*3! completions per p
    # pattern). Parity: wt(v xor f∘p) ≡ wt(v)+3 (mod 2).
    odd_checked = even_with = 0
    for v in itertools.product([0, 1], repeat=6):
        for f in balanced:
            feasible = any(
                sum(v[j] ^ f[p[j]] for j in range(6)) == 3
                for p in itertools.permutations(range(6)))
            if sum(v) % 2 == 1:
                check(not feasible, f"odd board completable v={v} f={f}")
                odd_checked += 1
            elif feasible:
                even_with += 1
    check(odd_checked == 32 * 20, "odd census size")
    check(even_with > 0, "even boundary: some even boards completable")
    print(f"odd boards: {odd_checked} (v,f) pairs, 0 completable; "
          f"even boards completable: {even_with} pairs")
    # F11 example: one swap in a third row closes boards two rows cannot.
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from example import rows, rank, board, solve
    prefixes = [[rows[r][j] for r in range(4)] for j in range(6)]
    start = [board(p) for p in prefixes]
    check(solve(start) is None, "identity boards obstructed")
    wins = 0
    for r in range(4):
        for k in range(1, 6):
            moved = [p.copy() for p in prefixes]
            moved[0][r], moved[k][r] = moved[k][r], moved[0][r]
            if solve([board(p) for p in moved]) is not None:
                wins += 1
    check(wins == 12, f"third-row swaps closing: {wins} != 12")
    print("F11 example: two-row completion impossible, "
          "12/20 one-swap third-row exchanges close")
    # Char-5 algebra census.
    for t in range(5):
        check(((1 - t) % 5 == 0) == (t == 1), "two-mark iff")
    for s in range(1, 5):
        val = (s + pow(s, -1, 5) + 3) % 5
        check((val == 0) == (s == 1), "three-mark discriminant")
    check(199065600 % 2 == 0 and 199065600 % 3 == 0
          and 199065600 % 5 == 0, "c6 vanishes mod 2,3,5")
    print("char-5: two-mark vanishes iff t=1 (MUB); three-mark iff s=1")
    print("ALL PASS")

if __name__ == "__main__":
    main()
