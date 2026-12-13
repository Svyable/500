// Exact cover search after Six.lean. Build with g++ -std=c++20 -O3.
// Labels are six selected flats. A point has a mask of labels. A line
// has a mask of points. Only points with identical labels are exchanged.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint64_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask all = bit(40) - 1;
int first(Mask x) { return std::countr_zero(x); }
void check(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Line {
    Mask points;
    std::array<int,6> pairs;
};

struct Search {
    unsigned labels[40]{};
    Mask earlier[40]{}, same[40]{};
    int index[40][40]{}, left[780]{}, right[780]{};
    std::vector<Line> lines;
    std::vector<int> options[780];
    std::vector<int> blocked;
    bool open[780]{};
    int available[780]{}, chosen[130]{};
    Mask join[40][40]{}, design[130]{}, star[40][13]{};
    long long labelled = 0, leaves = 0, failed = 0, shared = 0, survivors = 0;
    bool raw;

    explicit Search(int f, bool raw_count) : raw(raw_count) {
        check(f == 2 || f == 3, "unexpected number of fourfold points");
        int n = 0;
        auto add = [&](unsigned s) {
            check(n < 40, "too many supports");
            labels[n++] = s;
        };
        // By matching, relabel the omitted pairs as 01, 23, possibly 45.
        for (int i = 0; i < f; ++i) add(63u ^ (3u << (i * 2)));
        for (unsigned s = 1; s <= 63; ++s) {
            if (std::popcount(s) != 3) continue;
            bool covered = false;
            for (int i = 0; i < f; ++i) covered |= (labels[i] & s) == s;
            if (!covered) add(s);  // triple
        }
        for (unsigned s = 1; s <= 63; ++s) {
            if (std::popcount(s) != 2) continue;
            for (int i = 0; i < f; ++i)
                if ((labels[i] & s) == s) add(s);  // pair_balance
        }
        for (int i = 0; i < 6; ++i) {
            int k = 0;
            for (int j = 0; j < n; ++j) k += (labels[j] >> i) & 1u;
            check(k <= 13, "oversized plane");
            for (; k < 13; ++k) add(1u << i);
        }
        check(40 - n == f + 2, "wrong number of omitted points");
        // Unused entries are the points in no selected flat.
        int count = 0;
        for (int i = 0; i < 40; ++i) {
            for (int j = 0; j < 40; ++j)
                if (labels[i] == labels[j]) same[i] |= bit(j);
            for (int j = 0; j < i; ++j)
                if (labels[i] == labels[j]) earlier[i] |= bit(j);
            for (int j = i + 1; j < 40; ++j) {
                index[i][j] = count;
                left[count] = i;
                right[count] = j;
                open[count++] = true;
            }
        }
        // Each flat meets the line in one or four points. At most two
        // labels may contain it. Enumerate all four-point sets directly.
        for (int a = 0; a < 40; ++a)
        for (int b = a + 1; b < 40; ++b)
        for (int c = b + 1; c < 40; ++c)
        for (int d = c + 1; d < 40; ++d) {
            unsigned x = labels[a], y = labels[b], z = labels[c], w = labels[d];
            unsigned v = x & y;
            if ((x|y|z|w) != 63 || std::popcount(v) > 2 || v != (x&z) ||
                v != (x&w) || v != (y&z) || v != (y&w) || v != (z&w)) continue;
            Line line{bit(a)|bit(b)|bit(c)|bit(d),
                      {index[a][b],index[a][c],index[a][d],index[b][c],index[b][d],index[c][d]}};
            for (int e : line.pairs) {
                options[e].push_back(static_cast<int>(lines.size()));
                ++available[e];
            }
            lines.push_back(line);
        }
        blocked.resize(lines.size());
        int disjoint = 0;
        for (int i = 0; i < 780; ++i)
            disjoint += !(labels[left[i]] & labels[right[i]]);
        check(disjoint == 402, "unexpected disjoint support pair count");
        check(lines.size() == (f == 2 ? 536u : 548u), "unexpected candidate count");
    }

    // The least uncovered point belongs to exactly one line in any spread.
    bool spread(Mask todo) const {
        if (!todo) return true;
        for (Mask l : star[first(todo)])
            if ((l & todo) == l && spread(todo ^ l)) return true;
        return false;
    }

    bool pair_test() const {
        for (int i = 0; i < 130; ++i)
        for (int j = i + 1; j < 130; ++j) {
            Mask a = design[i], b = design[j];
            if (!(a & b) && !spread(all ^ a ^ b)) return false;
        }
        return true;
    }

    // Any flat on l and a point p off l consists of the four joins from
    // p to l. Verify closure and count distinct flats through each line.
    bool three_on_line() const {
        for (Mask l : design) {
            Mask used = 0;
            int n = 0;
            for (Mask x = all ^ l; x; x &= x-1) {
                int p = first(x);
                if (used & bit(p)) continue;
                Mask a = 0;
                for (Mask y = l; y; y &= y-1) a |= join[p][first(y)];
                check(std::popcount(a) == 13, "wrong cone size");
                bool flat = true;
                for (Mask b : design) {
                    int c = std::popcount(a & b);
                    if (c == 2 || c == 3) { flat = false; break; }
                }
                if (flat) {
                    used |= a;
                    if (++n >= 3) return true;
                }
            }
        }
        return false;
    }

    void inspect() {
        ++leaves;
        int count[40]{};
        for (int i = 0; i < 130; ++i) {
            const auto& line = lines[chosen[i]];
            design[i] = line.points;
            for (int e : line.pairs)
                join[left[e]][right[e]] = join[right[e]][left[e]] = line.points;
            for (Mask s = line.points; s; s &= s-1) {
                int v = first(s);
                check(count[v] < 13, "too many lines through point");
                star[v][count[v]++] = line.points;
            }
        }
        for (int c : count) check(c == 13, "point degree");
        if (!pair_test()) { ++failed; return; }
        if (three_on_line()) { ++shared; return; }
        ++survivors;
        if (survivors == 1) {
            std::cout << "Candidate point masks";
            for (auto k : design) std::cout << ' ' << k;
            std::cout << '\n';
        }
    }

    // A line on a pair with disjoint labels uses only such pairs. Solve
    // this component (402/6 lines) first. Within it prefer seen endpoints.
    int pivot(int depth, Mask seen) const {
        int best = 1000, e = -1;
        for (int pass = 0; pass < 2 && e < 0; ++pass) {
            for (int i = 0; i < 780; ++i) {
                if (!open[i] || available[i] >= best) continue;
                int a = left[i], b = right[i];
                if (depth < 67 && (labels[a] & labels[b])) continue;
                if (!pass && (!(seen & bit(a)) || !(seen & bit(b)))) continue;
                e = i;
                best = available[i];
                if (best <= 1) break;
            }
        }
        check(e >= 0, "no pivot");
        return e;
    }

    // Restore each suppressed choice of equally labelled points.
    long long multiplicity(Mask seen, Mask next) const {
        long long result = 1;
        for (Mask m = next ^ seen; m;) {
            Mask group = same[first(m)];
            int n = std::popcount(group & ~seen), k = std::popcount(m & group);
            for (int i = 1; i <= k; ++i) result = result * (n-i+1) / i;
            m &= ~group;
        }
        return result;
    }

    void dfs(int depth, Mask seen, long long weight) {
        if (depth == 67) labelled += weight;
        if (raw && depth == 67) { ++leaves; return; }
        if (depth == 130) { inspect(); return; }
        int e = pivot(depth, seen);
        seen |= bit(left[e]) | bit(right[e]);
        for (int t : options[e]) {
            if (blocked[t]) continue;
            const auto& line = lines[t];
            Mask next = seen | line.points;
            // Fix the pivot endpoints. Among as yet unused points with the
            // same label choose an initial segment. Permuting the others
            // fixes every earlier line and the current pivot.
            bool skip = false;
            if (!raw) for (Mask m = next ^ seen; m; m &= m-1) {
                if (earlier[first(m)] & ~next) { skip = true; break; }
            }
            if (skip) continue;
            chosen[depth] = t;
            for (int j : line.pairs) {
                open[j] = false;
                for (int k : options[j]) if (blocked[k]++ == 0)
                    for (int w : lines[k].pairs) --available[w];
            }
            dfs(depth+1, next, depth < 67 && !raw ? weight * multiplicity(seen,next) : weight);
            for (int j : line.pairs) {
                open[j] = true;
                for (int k : options[j]) if (--blocked[k] == 0)
                    for (int w : lines[k].pairs) ++available[w];
            }
        }
    }

    void run() {
        Mask seen = 0;
        for (int i = 0; i < 40; ++i)
            if (raw || std::count(labels,labels+40,labels[i]) == 1) seen |= bit(i);
        dfs(0, seen, 1);
    }
};
} // namespace

int main(int argc, char** argv) {
    bool raw = argc == 2 && std::string(argv[1]) == "--raw-count";
    check(argc == 1 || raw, "expected optional --raw-count");
    for (int f : {2,3}) {
        Search s(f, raw);
        s.run();
        std::cout << s.labelled << " labelled disjoint-component solutions, ";
        check(s.labelled == (f == 2 ? 4850688 : 7633920), "weight mismatch");
        std::cout << f << " fourfold points, " << s.leaves;
        if (raw) {
            std::cout << " unpruned leaves" << std::endl;
            check(s.leaves == (f == 2 ? 4850688 : 7633920), "raw count mismatch");
        } else {
            std::cout << " leaves, " << s.failed << " fail spread extension, "
                      << s.shared << " have a shared line, " << s.survivors
                      << " survive" << std::endl;
            check(!s.survivors && s.shared == 1 && s.failed + s.shared == s.leaves,
                  "unexpected survivor or missing positive control");
            check(s.leaves == (f == 2 ? 404224 : 751232), "leaf count mismatch");
        }
    }
}
