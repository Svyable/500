// Read the offsets recovered from the Lean numeral by verify.py.
// All interval counts and comparisons use integers.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    constexpr int w = 515619, h = 43725, surplus = 1018;
    std::vector<int> a;
    for (int x; std::cin >> x;) {
        if (x < 1 || x > w || (!a.empty() && x <= a.back())) return 1;
        a.push_back(x);
    }
    if (!std::cin.eof() || a.size() != h || a.front() != 1 || a.back() != w) return 2;
    std::vector<int> cap(w+1, 1);
    cap[0] = cap[1] = 0;
    for (int p = 2; p*p <= w; ++p) {
        if (cap[p]) for (int j = p*p; j <= w; j += p) cap[j] = 0;
    }
    std::partial_sum(cap.begin(), cap.end(), cap.begin());
    cap[0] = cap[1] = 1;
    if (cap[w] != h-surplus) return 3;

    // Best total surplus in disjoint intervals among the first j points.
    std::vector<int> d(h+1), kept;
    for (int j = 0; j < h; ++j) {
        int best = d[j];
        for (int i = 0; i <= j; ++i) {
            int count = j-i+1;
            int excess = count - cap[a[j]-a[i]+1];
            if (1LL*h*excess > 1LL*surplus*count) return 4;
            best = std::max(best, d[i]+excess);
        }
        d[j+1] = best;
        if (best == d[j]) kept.push_back(a[j]);
    }
    if (d[h] != surplus || kept.size() != h-surplus) return 5;

    // This legality certificate alone suffices for the upper bound.
    for (int j = 0; j < h-surplus; ++j)
        for (int i = 0; i <= j; ++i)
            if (j-i+1 > cap[kept[j]-kept[i]+1]) return 6;
    std::cout << "All endpoints passed. Optimal deletions " << d[h]
              << ", retained " << kept.size() << '\n';
}
