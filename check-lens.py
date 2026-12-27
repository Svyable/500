# Independent integer check of the three-band lens. No Lean computation reused.
# For each k it builds the word, computes the heaviest weakly increasing and weakly
# decreasing subsequences by dynamic programming, and checks the threshold arithmetic.

def require(ok, message):
    if not ok:
        raise ValueError(message)

def tri(m):
    return m*(m-1)//2

def lens(k):
    j = k-3
    M = (j+3)*(j+1)
    H = (j+3)*M
    L = (j+1)*M + j + 1
    c = (j+2)*M - 1
    a = j+1
    word = [H]
    word += [L-(n-1) for n in range(1, j+3)]
    word += [H+(n-j-2) for n in range(j+3, 2*j+3)]
    word += [c + m//a - m % a for m in range(a*a)]
    word += [H+j+1, L-j-2]
    g = a*a
    word += [H+j-(n-(2*j+5+g)) for n in range(2*j+5+g, 3*j+5+g)]
    word += [L-j-1+(n-(3*j+5+g)) for n in range(3*j+5+g, 4*j+7+g)]
    word += [H]
    S = (j+3)*(j+2)*M + tri(j+2)
    return word, S

def heaviest(word, ok):
    best = []
    for i, w in enumerate(word):
        best.append(w + max([best[l] for l in range(i) if ok(word[l], w)], default=0))
    return max(best)

count = 0
for k in range(3, 23):
    word, S = lens(k)
    require(len(word) == k*k, "length is k^2")
    require(min(word) >= 0, "nonnegative piles")
    up = heaviest(word, lambda p, q: p <= q)
    dn = heaviest(word, lambda p, q: p >= q)
    require(up <= S and dn <= S, "every monotone subsequence within the cap")
    require(max(up, dn) == S, "the cap is attained")
    N = sum(word)
    require(N + k*tri(k) - k*S == 1, "one coin over the threshold test")
    require(N - k*k*(k*(k-1)*(k-2)-1) == k+1, "total sits above k^2 (k(k-1)(k-2) - 1)")
    count += 1

print(f"three-band lens: {count} values of k checked (k = 3..22)")
