// Exact all-split classification of lifts of the eleven known cores.
//
// A lift appends one coordinate to a 27-word length-nine core: the core
// words receive new symbols 0/1 according to a split mask M (bit i set
// means symbol 0), and t added words receive new symbol 2 with length-nine
// projections Y.  No restriction is placed on |M|; the balanced 13/14
// sector of graph_replay.cpp is the special case |M| in {13,14}.
//
// Necessary and sufficient conditions on (M, Y):
//  (1) for each y in Y, every pair of core words that does not triffer
//      with y on the nine old coordinates must lie on opposite sides of
//      M (otherwise that triple has no rainbow coordinate).  Hence M is
//      a proper colouring of the conflict graph G_y, i.e. one orientation
//      per bipartite connected component; if G_y is not bipartite, y can
//      occur in no lift at all.
//  (2) for each pair y,z in Y and each core word u, (u,y,z) must triffer
//      on the old coordinates (the new symbols are 0/1,2,2).
//  (3) each triple in Y must triffer on the old coordinates (new symbols
//      are 2,2,2).
// Core-core-core triples already triffer, and (1) is exactly the
// core-core-added condition, so (1)-(3) are also sufficient.
//
// Exhaustion: every feasible (M,Y) with t >= 1 has M a proper colouring
// of G_y for each y in Y, so M occurs among the enumerated colourings and
// Y is a subset of the candidate list grouped under M.  We enumerate all
// 19,683 suffixes y, all proper colourings of each bipartite G_y, group
// candidates by M, and test every subset of every candidate list against
// (2) and (3).  Splits with no candidate admit t = 0 only.  This is a
// finite computer-assisted upper bound; it is not a Lean kernel proof.
// The attaining 30-word lifts are checked independently in Lean
// (Cover399.lift30_all) and in verify_lift30.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = uint32_t;
constexpr int N = 19683;                 // 3^9 suffixes
constexpr Mask FULL = (Mask(1) << 27) - 1;

static int dig_[N][9];
static void require(bool b, const char* msg) {
    if (!b) throw std::runtime_error(msg);
}
static bool rainbow9(int a, int b, int c) {
    for (int k = 0; k < 9; ++k) {
        int x = dig_[a][k], y = dig_[b][k], z = dig_[c][k];
        if (x != y && x != z && y != z) return true;
    }
    return false;
}
// Full length-ten check of an explicit word list (base-three integers).
static bool check_code10(const std::vector<int>& words) {
    int n = int(words.size());
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (words[i] == words[j]) return false;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int l = j + 1; l < n; ++l) {
                bool ok = false;
                int a = words[i], b = words[j], c = words[l];
                for (int k = 0; k < 10 && !ok; ++k) {
                    int x = a % 3, y = b % 3, z = c % 3;
                    ok = (x != y && x != z && y != z);
                    a /= 3; b /= 3; c /= 3;
                }
                if (!ok) return false;
            }
    return true;
}

int main(int argc, char** argv) {
    require(argc == 2, "usage: all_split_replay cores.txt");
    for (int i = 0; i < N; ++i) {
        int t = i;
        for (int j = 0; j < 9; ++j) { dig_[i][j] = t % 3; t /= 3; }
    }
    std::ifstream in(argv[1]);
    require(bool(in), "cannot open input");

    // Expected exact census, appendix order.  cand[t] counts splits with
    // exactly t candidates; tdist[t] counts splits whose exact maximum
    // number of additions is t (t >= 1; splits with no candidate, which
    // admit only t = 0, are not enumerated).
    struct Expected {
        int bip;
        uint64_t incidences;
        uint64_t splits;
        uint64_t cand[10];
        uint64_t tdist[4];
        uint64_t bal2;  // balanced splits attaining exactly two additions
    };
    const Expected expected[11] = {
        {13203, 2583846, 2165022, {0,1965330,99144,43848,27216,12960,2592,12960,0,972},    {0,2040174,98496,26352}, 10368},
        {10803, 1606470, 1377786, {0,1261818,61572,27840,10848,7800,1560,5448,0,900},      {0,1317618,50568,9600},  4032},
        {8301,  1187274, 1044306, {0,974310,36708,14232,9516,4032,864,4032,288,324},       {0,1001082,36744,6480},  3120},
        {8275,  1153630, 1013302, {0,945882,34052,14456,9372,4032,864,4032,288,324},       {0,970362,36444,6496},   2784},
        {7947,  1165582, 1021494, {0,950242,37944,14408,9072,4320,864,4320,0,324},         {0,977734,35552,8208},   2632},
        {10665, 1790370, 1622664, {0,1539324,39474,23994,10044,4320,864,4320,0,324},       {0,1574856,39150,8658},  5724},
        {9123,  1235370, 1084206, {0,1010562,36120,18156,9540,4320,864,4320,0,324},        {0,1040490,35412,8304},  3204},
        {8718,  1204638, 1060536, {0,989988,36582,15006,9420,4032,864,4032,288,324},       {0,1017036,36942,6558},  2832},
        {11637, 1900962, 1627020, {0,1483380,74250,41364,10800,9612,1404,5292,0,918},      {0,1561032,56268,9720},  4212},
        {10863, 1489710, 1314234, {0,1220154,50868,27516,3600,7416,1272,2256,0,1152},      {0,1278786,33600,1848},  3432},
        {9963,  1814994, 1587438, {0,1461564,67392,40230,3780,9936,972,2376,0,1188},       {0,1543158,43308,972},   3780},
    };
    // Attaining examples: split mask (bit set = new symbol 0) and the
    // three added suffixes.  Cores 1-10 share one example; core 11 differs.
    const Mask exampleMask[11] = {7755,7755,7755,7755,7755,7755,7755,7755,7755,7755,5590};
    const int exampleY[11][3] = {
        {4622,8014,14343},{4622,8014,14343},{4622,8014,14343},{4622,8014,14343},
        {4622,8014,14343},{4622,8014,14343},{4622,8014,14343},{4622,8014,14343},
        {4622,8014,14343},{4622,8014,14343},{4734,6318,14454},
    };

    for (int k = 0; k < 11; ++k) {
        std::array<int, 27> core{};
        for (auto& x : core) {
            require(bool(in >> x), "missing core word");
            require(x >= 0 && x < N, "core word out of range");
        }
        for (int i = 0; i < 27; ++i)
            for (int j = i + 1; j < 27; ++j) {
                require(core[i] != core[j], "duplicate core word");
                for (int l = j + 1; l < 27; ++l)
                    require(rainbow9(core[i], core[j], core[l]), "bad donor triple");
            }

        // Positive control: the attaining 30-word lift, checked directly
        // in length ten.  Falsifier control: duplicating an added suffix
        // must be rejected.  Boundary: profile is exactly (8,19,3).
        {
            std::vector<int> words;
            for (int i = 0; i < 27; ++i)
                words.push_back(core[i] + ((exampleMask[k] >> i & 1) ? 0 : N));
            for (int y : exampleY[k]) words.push_back(y + 2 * N);
            require(words.size() == 30, "example size");
            require(__builtin_popcount(exampleMask[k]) == 8, "example profile");
            require(check_code10(words), "attaining lift rejected");
            words[29] = words[28];
            require(!check_code10(words), "duplicate mutant accepted");
        }

        // Enumerate (split, candidate) incidences.
        std::vector<std::pair<Mask, int>> inc;
        inc.reserve(2600000);
        int bip = 0;
        for (int y = 0; y < N; ++y) {
            Mask adj[27] = {};
            for (int i = 0; i < 27; ++i)
                for (int j = i + 1; j < 27; ++j)
                    if (!rainbow9(core[i], core[j], y)) {
                        adj[i] |= Mask(1) << j;
                        adj[j] |= Mask(1) << i;
                    }
            std::vector<std::pair<Mask, Mask>> comps;
            Mask todo = FULL;
            bool bad = false;
            while (todo && !bad) {
                Mask cur = Mask(1) << __builtin_ctz(todo), a = cur, b = 0;
                todo ^= cur;
                int side = 0;
                while (cur) {
                    Mask next = 0, c = cur;
                    while (c) {
                        int v = __builtin_ctz(c);
                        c &= c - 1;
                        next |= adj[v];
                    }
                    if (next & (side ? b : a)) { bad = true; break; }
                    next &= ~(a | b);
                    if (side) a |= next; else b |= next;
                    todo &= ~next;
                    cur = next;
                    side ^= 1;
                }
                comps.emplace_back(a, b);
            }
            if (bad) continue;
            ++bip;
            std::vector<Mask> masks = {0};
            for (auto [a, b] : comps) {
                std::vector<Mask> nm;
                nm.reserve(masks.size() * 2);
                for (Mask m : masks) { nm.push_back(m | a); nm.push_back(m | b); }
                masks = std::move(nm);
            }
            for (Mask m : masks) inc.emplace_back(m, y);
        }
        std::sort(inc.begin(), inc.end());

        // Condition (2): y,z compatible iff every core word is separated.
        Mask cmask[9][3] = {};
        for (int i = 0; i < 27; ++i)
            for (int j = 0; j < 9; ++j)
                cmask[j][dig_[core[i]][j]] |= Mask(1) << i;
        auto compatible = [&](int y, int z) {
            Mask seen = 0;
            for (int j = 0; j < 9; ++j)
                if (dig_[y][j] != dig_[z][j])
                    seen |= cmask[j][3 - dig_[y][j] - dig_[z][j]];
            return seen == FULL;
        };

        uint64_t cand[10] = {}, tdist[4] = {}, splits = 0, bal2 = 0;
        int maxcand = 0, maxt = 0, balmax = 0;
        for (size_t i = 0; i < inc.size();) {
            size_t j = i;
            while (j < inc.size() && inc[j].first == inc[i].first) ++j;
            int m = int(j - i);
            require(m <= 9, "candidate list larger than nine");
            ++splits;
            ++cand[m];
            maxcand = std::max(maxcand, m);
            std::vector<int> ys;
            for (size_t t = i; t < j; ++t) ys.push_back(inc[t].second);
            // Exact maximum feasible subset: test subsets by decreasing size.
            int bt = 0;
            for (int t = m; t >= 1 && bt == 0; --t) {
                for (uint32_t sub = 0; sub < (1u << m); ++sub) {
                    if (__builtin_popcount(sub) != t) continue;
                    int sel[9], s = 0;
                    for (int q = 0; q < m; ++q)
                        if (sub >> q & 1) sel[s++] = ys[q];
                    bool ok = true;
                    for (int a = 0; a < t && ok; ++a)
                        for (int b = a + 1; b < t; ++b)
                            if (!compatible(sel[a], sel[b])) ok = false;
                    for (int a = 0; a < t && ok; ++a)
                        for (int b = a + 1; b < t && ok; ++b)
                            for (int c = b + 1; c < t; ++c)
                                if (!rainbow9(sel[a], sel[b], sel[c])) ok = false;
                    if (ok) { bt = t; break; }
                }
            }
            require(bt >= 1 && bt <= 3, "maximum additions outside 1..3");
            ++tdist[bt];
            maxt = std::max(maxt, bt);
            int pc = __builtin_popcount(inc[i].first);
            if (pc == 13 || pc == 14) {
                balmax = std::max(balmax, bt);
                if (bt == 2) ++bal2;
            }
            i = j;
        }

        const Expected& e = expected[k];
        require(bip == e.bip, "bipartite graph count mismatch");
        require(inc.size() == e.incidences, "incidence count mismatch");
        require(splits == e.splits, "split count mismatch");
        for (int t = 0; t < 10; ++t) require(cand[t] == e.cand[t], "candidate census mismatch");
        for (int t = 0; t < 4; ++t) require(tdist[t] == e.tdist[t], "maximum census mismatch");
        require(bal2 == e.bal2, "balanced attaining count mismatch");
        require(maxcand == 9 && maxt == 3 && balmax == 2, "exact maxima mismatch");
        std::cout << "core " << k + 1 << ": " << bip << " bipartite graphs, "
                  << inc.size() << " (split, candidate) incidences, " << splits
                  << " splits with a candidate; max candidates 9, exact max "
                     "additions 3 (balanced max 2); "
                  << tdist[3] << " splits attain three additions\n";
    }
    int extra;
    require(!(in >> extra), "unexpected input");
    std::cout << "All eleven known cores: exact all-split lift maximum is "
                 "30 words (27+3), attained at profile (8,19,3); no lift "
                 "of any split reaches 31.\n";
}
