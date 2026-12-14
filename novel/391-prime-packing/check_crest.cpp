// Independent replay from residue data. No Python or Lean input needed.
// Also certify the exact minimum deletion count for this one example.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    constexpr int w = 3998105, h = 290694, surplus = 7677;
    std::vector<int> cap(w+1,1), live(w+1,1), a;
    cap[0] = cap[1] = 0;
    int omissions = 0;
    for (int p = 2; p <= w; ++p) {
        if (!cap[p]) continue;
        if (p <= w/p)
            for (int j = p*p; j <= w; j += p) cap[j] = 0;
        if (p <= h) {
            int r;
            if (!(std::cin >> r) || r < 0 || r >= p) return 1;
            for (int j = r; j <= w; j += p) live[j] = 0;
            ++omissions;
        }
    }
    std::cin >> std::ws;
    if (!std::cin.eof() || omissions != 25285) return 2;
    for (int i = 1; i <= w; ++i) if (live[i]) a.push_back(i);
    if (a.size() != h || a.front() != 1 || a.back() != w) return 3;
    std::partial_sum(cap.begin(),cap.end(),cap.begin());
    if (cap[w] != h-surplus) return 4;
    cap[0] = cap[1] = 1;

    // d[j] is the best disjoint surplus up to (but excluding) index j.
    // Moving the left endpoint back by r positions adds r points and
    // never lowers capacity. d[i-r] cannot exceed d[i]. Thus the new
    // candidate is bounded by d[i]+excess+r. The ratio test's slack
    // can fall by at most (h-surplus)*r. Skip only jointly safe positions.
    std::vector<int> d(h+1), kept;
    std::int64_t visits = 0;
    for (int j = 0; j < h; ++j) {
        int best = d[j];
        for (int i = j; i >= 0;) {
            ++visits;
            int count = j-i+1;
            int excess = count - cap[a[j]-a[i]+1];
            std::int64_t slack = 1LL*surplus*count - 1LL*h*excess;
            if (slack < 0) return 5;
            best = std::max(best,d[i]+excess);
            i -= 1 + std::min<std::int64_t>(best-d[i]-excess,slack/(h-surplus));
        }
        d[j+1] = best;
        if (best == d[j]) kept.push_back(a[j]);
    }
    if (d[h] != surplus || kept.size() != h-surplus) return 6;

    // Verify the retained set directly. Every nonempty interval can be
    // shortened to its extreme retained points without increasing capacity.
    for (int j = 0; j < h-surplus; ++j) {
        for (int i = j; i >= 0;) {
            ++visits;
            int slack = cap[kept[j]-kept[i]+1] - (j-i+1);
            if (slack < 0) return 7;
            i -= 1 + slack;
        }
    }
    std::cout << "Offsets " << h << ", primes " << cap[w] << ", optimal deletions "
              << d[h] << ", retained " << kept.size() << ", endpoints visited " << visits << '\n';
}
