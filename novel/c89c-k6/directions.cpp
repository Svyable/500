// Recount the Parmar sign-split K6 graphon for every soft weight q.
// C++17. See README.md for the orbit and parity reductions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>

using Tuple = std::array<int, 6>;
using Count = std::uint64_t;
struct Edge { int i, j; };

int parity(unsigned x) {
    return __builtin_parity(x);
}

int Q(int v) {
    return ((v & 3) != 0) ^ ((v & 12) == 8);
}

// Return -1 outside the four soft directions.
int phase(int v, int d) {
    switch (d) {
        case 1:  return (v >> 1) & 1;
        case 3:  return 0;
        case 6:  return parity(v & 14);
        case 14: return parity(v & 6);
        default: return -1;
    }
}

std::map<Tuple, int> representatives() {
    std::map<Tuple, int> reps;
    for (int m = 0; m < 32768; ++m) {
        Tuple a{};
        for (int i = 1; i < 6; ++i) a[i] = (m >> (3*(i-1))) & 7;
        Tuple best = a;
        std::sort(best.begin(), best.end());
        for (int x = 1; x < 8; ++x)
        for (int y = 1; y < 8; ++y) if (x != y)
        for (int z = 1; z < 8; ++z) if (z != x && z != y && z != (x^y)) {
            Tuple b{};
            for (int i = 1; i < 6; ++i)
                b[i] = (a[i]&1 ? x : 0) ^ (a[i]&2 ? y : 0) ^ (a[i]&4 ? z : 0);
            std::sort(b.begin(), b.end());
            best = std::min(best, b);
        }
        ++reps[best];
    }
    if (reps.size() != 26) throw std::logic_error("bad orbit count");
    return reps;
}

int main() {
    static Count hist[2][65536]{}; // blue, red
    Count tuples = 0;
    for (auto [w, mult] : representatives()) {
        Edge same[15], diff[15];
        int s = 0, t = 0;
        unsigned pivot[18]{}, tag[18]{}, tests[15]{};
        int ntests = 0;

        // Eliminate the equations for the u labels. Each dependency
        // supplies one parity check on the t-bit right hand side.
        for (int j = 1; j < 6; ++j) for (int i = 0; i < j; ++i) {
            int d = w[i] ^ w[j];
            if (!d) {
                same[s++] = {i,j};
                continue;
            }
            unsigned row = (d << (3*i)) | (d << (3*j));
            unsigned rhs = 1u << t;
            diff[t++] = {i,j};
            while (row) {
                int p = __builtin_ctz(row);
                if (!pivot[p]) {
                    pivot[p] = row;
                    tag[p] = rhs;
                    break;
                }
                row ^= pivot[p];
                rhs ^= tag[p];
            }
            if (!row) tests[ntests++] = rhs;
        }
        bool ok[32768];
        for (int b = 0; b < (1 << t); ++b) {
            ok[b] = true;
            for (int j = 0; j < ntests; ++j)
                if (parity(b & tests[j])) ok[b] = false;
        }
        const Count scale = Count(mult) << (15 - t + ntests);
        tuples += Count(mult) << 40;

        // Fix v0=0. A simultaneous translation of the v labels can
        // be compensated by a linear correction to the split bits.
        for (int m = 0; m < (1 << 20); ++m) {
            const Tuple v{0,m&15,(m>>4)&15,(m>>8)&15,(m>>12)&15,m>>16};
            int weight[15], mask[15], sign[15], soft = 0, colors = 3;
            for (int j = 0; j < s; ++j) {
                auto [a,b] = same[j];
                int d = v[a] ^ v[b], z = phase(v[a], d);
                if (z < 0) colors &= 1 << Q(d);
                else {
                    mask[soft] = (1 << a) | (1 << b);
                    weight[soft] = d==1?1:d==3?16:d==6?256:4096; sign[soft++] = z;
                }
            }
            if (!colors) continue;
            unsigned rhs = 0;
            for (int j = 0; j < t; ++j) {
                auto [a,b] = diff[j];
                rhs |= Q(v[a] ^ v[b]) << j;
            }
            if (!ok[rhs]) colors &= 2;
            if (!ok[rhs ^ ((1u << t)-1)]) colors &= 1;
            if (!colors) continue;
            if (!soft) {
                for (int c = 0; c < 2; ++c)
                    if ((colors >> c) & 1) hist[c][0] += 32 * scale;
                continue;
            }
            for (int bits = 0; bits < 64; bits += 2) {
                int k = 0, hit=0;
                for (int j = 0; j < soft; ++j)
                    if(sign[j] ^ parity(bits & mask[j])) {k+=weight[j]; ++hit;}
                if (colors & 2) hist[1][k] += scale;
                if ((colors & 1) && hit == soft) hist[0][k] += scale;
            }
        }
    }
    if (tuples != (Count(1) << 55)) throw std::logic_error("bad total");
    for (int c = 0; c < 2; ++c)
        for (int k = 0; k < 65536; ++k)
            if(hist[c][k]) std::cout << c << ' ' << k << ' ' << hist[c][k] << '\n';
}
