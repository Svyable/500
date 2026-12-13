// Exact cover for Five.Classification. See FIVE.md for normalization and replay.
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
    Mask design[130]{}, star[40][13]{};
    long long labelled = 0, leaves = 0;
    bool count_only;

    explicit Search(int f, bool fast_count) : count_only(fast_count) {
        check(f == 0 || f == 1, "unexpected number of fourfold points");
        int n = 0;
        auto add = [&](unsigned s) {
            check(n < 40, "too many supports");
            labels[n++] = s;
        };
        // Normalize the possible fourfold support to 0123.
        for (int i = 0; i < f; ++i) add(15u);
        for (unsigned s = 1; s <= 31; ++s) {
            if (std::popcount(s) != 3) continue;
            bool covered = false;
            for (int i = 0; i < f; ++i) covered |= (labels[i] & s) == s;
            if (!covered) add(s);  // triple
        }
        for (unsigned s = 1; s <= 31; ++s) {
            if (std::popcount(s) != 2) continue;
            add(s);
            for (int i = 0; i < f; ++i)
                if ((labels[i] & s) == s) add(s);  // pair_balance_general
        }
        for (int i = 0; i < 5; ++i) {
            int k = 0;
            for (int j = 0; j < n; ++j) k += (labels[j] >> i) & 1u;
            check(k <= 13, "oversized plane");
            for (; k < 13; ++k) add(1u << i);
        }
        check(40 - n == f + 5, "wrong number of omitted points");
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
            if ((x|y|z|w) != 31 || std::popcount(v) > 2 || v != (x&z) ||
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
        check(disjoint == 450, "unexpected disjoint support pair count");
        check(lines.size() == (f == 0 ? 1195u : 1219u), "unexpected candidate count");
    }

    // An edge between uncovered points is coloured by the smaller
    // nonempty support on its line. See FIVE.md for the two orbit actions.
    int nz = 0, special = 0, edge[15]{}, col[15]{}, seeds = 0;
    using Order = std::array<int,15>;
    std::vector<Order> perm;
    std::vector<std::array<int,32>> relabel;

    int color(int t) const {
        for (Mask m = lines[t].points; m; m &= m-1) {
            unsigned c = labels[first(m)];
            if (c && std::popcount(c) <= 2) return c;
        }
        throw std::runtime_error("missing color");
    }

    void edge_order() {
        int n = std::popcount(same[39]), base = 40-n;
        special = n == 6 ? 3 : 0;
        int loc[6][6]{};
        // Put the fixed matching first when there are six uncovered points.
        for (int pass = 0; pass < 2; ++pass)
        for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j) {
            if ((pass == 0) != (n == 6 && i/2 == j/2)) continue;
            loc[i][j] = loc[j][i] = nz;
            edge[nz++] = index[i+base][j+base];
        }
        int p[] = {0,1,2,3,4,5};
        do {
            Order o{};
            bool ok = true;
            for (int k = 0; k < nz; ++k) {
                int e = edge[k];
                o[k] = loc[p[left[e]-base]][p[right[e]-base]];
                if ((k < special) != (o[k] < special)) ok = false;
            }
            if (ok) perm.push_back(o);
        } while (std::next_permutation(p,p+n));
        do {
            std::array<int,32> r{};
            for (int c = 0; c < 32; ++c)
                for (int i = 0; i < 5; ++i)
                    if (c & bit(i)) r[c] |= bit(p[i]);
            relabel.push_back(r);
        } while (std::next_permutation(p,p+(n == 6 ? 4 : 5)));
        check(perm.size() == (special ? 48u : 120u), "zero group");
        check(relabel.size() == (special ? 24u : 120u), "label group");
    }

    // Return zero for a nonminimal colouring. The first ordinary colour
    // has already been normalized to the least pair mask, 3.
    long long orbit() const {
        int aut = 0;
        for (const auto& o : perm) for (const auto& r : relabel) {
            if (r[col[o[special]]] != 3) continue;
            int k = special+1;
            while (k < nz && r[col[o[k]]] == col[k]) ++k;
            if (k == nz) ++aut;
            else if (r[col[o[k]]] < col[k]) return 0;
        }
        check(aut > 0 && perm.size()*relabel.size()%aut == 0, "stabilizer");
        return perm.size()*relabel.size()/aut * (special ? 15*6*64 : 1);
    }

    // Solve the five independent exact covers with one common label.
    std::vector<int> required, singles[5];
    using Part = std::array<int,9>;
    std::vector<Part> parts[5];

    unsigned common(int e) const { return labels[left[e]] & labels[right[e]]; }

    void build(int i, Part& p, int d) {
        if (d == 9) { parts[i].push_back(p); return; }
        int e = 0;
        while (e < 780 && (!open[e] || common(e) != bit(i))) ++e;
        check(e < 780, "pivot missing");
        for (int t : options[e]) {
            if (blocked[t]) continue;
            p[d] = t;
            for (int j : lines[t].pairs) {
                open[j] = false;
                for (int k : options[j]) ++blocked[k];
            }
            build(i,p,d+1);
            for (int j : lines[t].pairs) {
                open[j] = true;
                for (int k : options[j]) --blocked[k];
            }
        }
    }

    void interiors() {
        for (int t = 0; t < static_cast<int>(lines.size()); ++t) {
            unsigned c = common(lines[t].pairs[0]);
            if (std::popcount(c) == 2) required.push_back(t);
            if (std::popcount(c) == 1) singles[first(c)].push_back(t);
        }
        check(required.size() == 10, "double lines");
        for (int e = 0; e < 780; ++e)
            if (std::popcount(common(e)) == 2)
                check(options[e].size() == 1, "unforced double pair");
        for (int i = 0; i < 5; ++i) {
            Part p;
            build(i,p,0);
            check(parts[i].size() == (special && i < 4 ? 8u : 6u), "interior count");
        }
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

    long long total = 0, passed = 0;

    void inspect() {
        ++total;
        int count[40]{};
        for (int i = 0; i < 130; ++i) {
            Mask l = design[i] = lines[chosen[i]].points;
            for (Mask s = l; s; s &= s-1) {
                int v = first(s);
                check(count[v] < 13, "point degree overflow");
                star[v][count[v]++] = l;
            }
        }
        for (int c : count) check(c == 13, "point degree");
        if (!pair_test()) return;
        ++passed;
        // The separate check compares these to the embedded certificates.
        std::cout << "design " << special/3;
        for (Mask m : design) std::cout << ' ' << m;
        std::cout << '\n';
    }

    void complete(int i, const unsigned *poss) {
        if (i == 5) { inspect(); return; }
        for (unsigned j = 0; j < parts[i].size(); ++j) {
            if (!(poss[i] & bit(j))) continue;
            std::copy(parts[i][j].begin(),parts[i][j].end(),chosen+75+9*i);
            complete(i+1,poss);
        }
    }

    // Use only the free lines to cover the last 28 points of a spread.
    int deg[40]{};
    bool extend(Mask todo) const {
        if (!todo) return true;
        int x = first(todo);
        for (int j = 0; j < deg[x]; ++j) {
            Mask l = star[x][j];
            if ((l & todo) == l && extend(todo ^ l)) return true;
        }
        return false;
    }

    long long filtered = 0;
    void test() {
        std::fill(deg,deg+40,0);
        for (int i = 0; i < 75; ++i) {
            Mask m = lines[chosen[i]].points;
            for (Mask s = m; s; s &= s-1) {
                int v = first(s);
                check(deg[v] < 13, "free degree overflow");
                star[v][deg[v]++] = m;
            }
        }
        unsigned poss[5];
        for (int i = 0; i < 5; ++i) poss[i] = bit(parts[i].size())-1;
        // Design.seven_free: two disjoint forced lines leave one label i.
        // Keep every interior for i with a line completing such a spread.
        for (int a : required) for (int b : required) {
            if (a >= b) continue;
            Mask m = lines[a].points | lines[b].points;
            if (std::popcount(m) != 8) continue;
            unsigned rest = 31u & ~(common(lines[a].pairs[0]) | common(lines[b].pairs[0]));
            check(std::popcount(rest) == 1, "wrong residual label count");
            int i = first(rest);
            unsigned good = 0;
            for (int t : singles[i]) {
                Mask l = lines[t].points;
                if ((m & l) || !extend(all ^ m ^ l)) continue;
                for (unsigned j = 0; j < parts[i].size(); ++j) {
                    const auto& p = parts[i][j];
                    if (std::find(p.begin(),p.end(),t) != p.end()) good |= bit(j);
                }
            }
            poss[i] &= good;
            if (!poss[i]) return;
        }
        ++filtered;
        complete(0,poss);
    }

    // A line on a pair with disjoint labels uses only such pairs. Solve
    // this component (450/6 lines) first. Within it prefer seen endpoints.
    int pivot(int depth, Mask seen) const {
        if (depth < nz) return edge[depth];
        int best = 1000, e = -1;
        for (int pass = 0; pass < 2 && e < 0; ++pass) {
            for (int i = 0; i < 780; ++i) {
                if (!open[i] || available[i] >= best) continue;
                int a = left[i], b = right[i];
                if (labels[a] & labels[b]) continue;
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
        if (nz && depth == nz) {
            weight = orbit();
            if (!weight) return;
            ++seeds;
        }
        if (depth == 75) {
            labelled += weight;
            ++leaves;
            if (!count_only) test();
            return;
        }
        int e = pivot(depth, seen);
        seen |= bit(left[e]) | bit(right[e]);
        for (int t : options[e]) {
            if (blocked[t]) continue;
            if (depth < nz) {
                int c = color(t);
                if ((depth < special) != (c == 16)) continue;
                if (depth == special && c != 3) continue;
                col[depth] = c;
            }
            const auto& line = lines[t];
            Mask next = seen | line.points;
            // Fix the pivot endpoints. Among as yet unused points with the
            // same label choose an initial segment. Permuting the others
            // fixes every earlier line and the current pivot.
            bool skip = false;
            for (Mask m = next ^ seen; m; m &= m-1) {
                if (earlier[first(m)] & ~next) { skip = true; break; }
            }
            if (skip) continue;
            chosen[depth] = t;
            for (int j : line.pairs) {
                open[j] = false;
                for (int k : options[j]) if (blocked[k]++ == 0)
                    for (int w : lines[k].pairs) --available[w];
            }
            dfs(depth+1, next, depth < nz ? weight : weight * multiplicity(seen,next));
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
            if (std::count(labels,labels+40,labels[i]) == 1) seen |= bit(i);
        if (!count_only) {
            edge_order();
            interiors();
            std::copy(required.begin(),required.end(),chosen+120);
        }
        dfs(0, seen, 1);
    }
};
} // namespace

int main(int argc, char** argv) {
    bool count = argc == 2 && std::string(argv[1]) == "--count";
    check(argc == 1 || count, "expected optional --count");
    for (int f : {0,1}) {
        Search s(f,count);
        s.run();
        std::cout << "f=" << f << " labelled=" << s.labelled << " leaves=" << s.leaves;
        check(s.labelled == (f ? 4292155146240LL : 651504384000LL), "weight mismatch");
        if (!count) {
            std::cout << " seeds=" << s.seeds << " filtered=" << s.filtered
                      << " tested=" << s.total << " passed=" << s.passed;
            check(s.seeds == (f ? 115 : 283), "seed mismatch");
            check(s.leaves == (f ? 372461 : 30454), "free count mismatch");
            check(s.filtered == (f ? 13328 : 460), "filter mismatch");
            check(s.total == (f ? 956160 : 463), "completion mismatch");
            check(s.passed == 1, "unexpected spread count");
        }
        std::cout << std::endl;
    }
}
