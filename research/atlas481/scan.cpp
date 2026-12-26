// Independent arithmetic search, outside the Lean trust boundary.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
constexpr U limit = 500000000;
constexpr U block = 1000000;
static_assert(limit % block == 0 && limit < (U{1} << 32));

U mul(U x, U y, U v) {
    return static_cast<__uint128_t>(x) * y % v;
}

U modpow(U q, U t, U v) {
    U x = 1;
    while (t) {
        if (t & 1) x = mul(x, q, v);
        q = mul(q, q, v);
        t >>= 1;
    }
    return x;
}

int main() {
    std::vector<U> primes;
    for (U q = 2; q*q <= limit; ++q) {
        bool prime = true;
        for (auto r : primes) {
            if (r*r > q) break;
            if (q % r == 0) {
                prime = false;
                break;
            }
        }
        if (prime) primes.push_back(q);
    }

    U count = 0, hits = 0;
    for (U start = 1; start <= limit; start += block) {
        // Zero denotes a prime or 1. Each composite is marked first by
        // its least prime divisor, which is at most sqrt(limit).
        std::vector<std::uint16_t> f(block);
        for (U p : primes) {
            U first = std::max(p*p, (start+p-1)/p*p);
            for (U j = first; j < start+block; j += p)
                if (!f[j-start]) f[j-start] = p;
        }
        for (U n = start; n < start+block; ++n) {
            U q = f[n-start];
            if (!q || n%3 == 1) continue;
            U r = n;
            while (r%q == 0) r /= q;
            if (r == 1) continue;
            U v = n*n+n+1, t = n+(n%3 == 2);
            t /= t & -t;
            ++count;
            if (modpow(q,t,v) == 1) {
                std::cout << "hit " << n << " " << q << " " << t << " " << v << std::endl;
                ++hits;
            }
        }
        if ((start+block-1) % 100000000 == 0)
            std::cout << start+block-1 << " " << count << " " << hits << std::endl;
    }
}
