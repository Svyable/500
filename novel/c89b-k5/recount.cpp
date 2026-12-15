// Direct enumeration of all block multisets, with multinomial weights.
// No orbit reductions or sign-expansion formula. Compile with C++20.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using Mask = std::array<std::uint64_t, 8>;
Mask support[512];
bool fractional[512][512];
long long hist[11];
int vertex[5];

void count(int depth, Mask available, int run, int divisor, int degree) {
    for (int i = 0; i < 8; ++i) {
        while (available[i]) {
            int v = 64*i + std::countr_zero(available[i]);
            int copies = depth && vertex[depth-1] == v ? run+1 : 1;
            int power = degree;
            for (int j = 0; j < depth; ++j) power += fractional[v][vertex[j]];
            vertex[depth] = v;
            if (depth == 4) {
                hist[power] += 120/(divisor*copies);
            } else {
                Mask next;
                for (int j = 0; j < 8; ++j) next[j] = available[j] & support[v][j];
                count(depth+1, next, copies, divisor*copies, power);
            }
            // Keep v available for repetitions until after the recursive call.
            available[i] &= available[i]-1;
        }
    }
}

int main() {
    // Input digits are blue, fractional, red (0,1,2) in row-major order.
    char c;
    int a[512][512];
    for (auto &row : a) for (int &x : row) {
        if (!(std::cin >> c)) return 1;
        x = c-'0';
        assert(0 <= x && x <= 2);
    }
    for (int color : {2,0}) {
        for (int i=0; i<512; ++i) {
            support[i].fill(0);
            for (int j=0; j<512; ++j) {
                assert(a[i][j] == a[j][i]);
                fractional[i][j] = a[i][j] == 1;
                if (fractional[i][j] || a[i][j] == color)
                    support[i][j/64] |= 1ULL << (j%64);
            }
        }
        Mask all;
        all.fill(~0ULL);
        count(0, all, 0, 1, 0);
        for (auto &n : hist) { std::cout << n << ' '; n = 0; }
        std::cout << std::endl;
    }
}
