// Atlas 476 char 3: attack on the floor-42 conjecture.
//
// Objective: total valid triple repartitions pi in (S_3)^6 for bases
// I, A, C over F_3 (constant repartitions contribute 6, so the
// nonconstant count is total - 6; floor 42 nonconstant = total 48).
//
// Exact restricted classes (orbit enumeration under simultaneous
// conjugation by colour/coordinate permutations, which preserves the
// count; extra-entry values normalised by column scaling):
//   * both monomial: alpha cycle-type representatives x all gamma,
//     count by the matching formula sum_M 2^{components(complement)};
//   * A monomial, supp(C) = 7 and supp(C) = 8 (one / two extra
//     entries outside a permutation transversal);
//   * supp(A) = supp(C) = 7.
// Lower supports are covered by the monomial / one-side classes.
// Plus: exact Hamming-distance-<=2 neighbourhood of the extremal
// certificate, and deterministic simulated annealing + elite
// crossover search for a total below 48 (none found).
//
// Falsifier controls: singular trap asserted singular (the historical
// unnormalised-pivot bug scored it rigid); identical bases boundary;
// conjugation-invariance spot checks against direct counting.
#include <bits/stdc++.h>
using namespace std;

static void require(bool ok, const char* msg) {
  if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
}

using Mat = array<array<int, 6>, 6>;
using Perm = array<int, 6>;
static int dig[729][6];
static int tcode[729][64];
static int ucode[729][64];

int detsmall(int a[6][6], int n) {
  int d = 1;
  for (int c = 0; c < n; c++) {
    int piv = -1;
    for (int r = c; r < n; r++) if (a[r][c] % 3) { piv = r; break; }
    if (piv < 0) return 0;
    if (piv != c) {
      for (int j = 0; j < n; j++) swap(a[piv][j], a[c][j]);
      d = -d;
    }
    int pc = ((a[c][c] % 3) + 3) % 3;
    int inv = (pc == 1 ? 1 : 2);
    d *= pc;
    for (int r = c + 1; r < n; r++) if (a[r][c]) {
      int f = ((a[r][c] % 3) + 3) % 3 * inv % 3;
      for (int j = c; j < n; j++) a[r][j] = (a[r][j] - f * a[c][j]) % 3;
    }
  }
  d %= 3; if (d < 0) d += 3;
  return d;
}

// detv[s]: determinant of the selection matrix choosing, in colour i,
// column i of I / A / C according to dig[s][i] in {0,1,2}.  Columns
// chosen from I are unit vectors, so detv[s] is the determinant of
// the submatrix on the remaining rows/columns.
void detv_all(const Mat& A, const Mat& C, int detv[729]) {
  for (int s = 0; s < 729; s++) {
    int S[6], ns = 0;
    bool inT[6] = {0};
    for (int i = 0; i < 6; i++) {
      if (dig[s][i]) S[ns++] = i; else inT[i] = true;
    }
    int rows[6], nr = 0;
    for (int r = 0; r < 6; r++) if (!inT[r]) rows[nr++] = r;
    int M[6][6];
    for (int j = 0; j < ns; j++) {
      int i = S[j];
      for (int q = 0; q < ns; q++) {
        int r = rows[q];
        M[q][j] = dig[s][i] == 1 ? A[r][i] : C[r][i];
      }
    }
    detv[s] = ns ? detsmall(M, ns) : 1;
  }
}

long long total_from_detv(const int detv[729]) {
  int F[729], nf = 0;
  for (int s = 0; s < 729; s++) if (detv[s]) F[nf++] = s;
  long long cnt = 0;
  for (int idx = 0; idx < nf; idx++) {
    int s = F[idx];
    for (int m = 0; m < 64; m++)
      if (detv[tcode[s][m]] && detv[ucode[s][m]]) cnt++;
  }
  return cnt;
}

long long total(const Mat& A, const Mat& C) {
  int d[729]; detv_all(A, C, d); return total_from_detv(d);
}

bool invertible(const Mat& A) {
  int M[6][6];
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = A[i][j];
  return detsmall(M, 6) != 0;
}

Mat parse(const char* s) {
  Mat A{}; int k = 0;
  for (int i = 0; i < 6; i++) { for (int j = 0; j < 6; j++) A[i][j] = s[k++] - '0'; k++; }
  return A;
}

string show(const Mat& M) {
  string s;
  for (int i = 0; i < 6; i++) {
    for (int j = 0; j < 6; j++) s += char('0' + M[i][j]);
    s += ';';
  }
  return s;
}

Perm compose(const Perm& a, const Perm& b) {
  Perm c; for (int i = 0; i < 6; i++) c[i] = a[b[i]]; return c;
}
Perm inverse(const Perm& a) {
  Perm c; for (int i = 0; i < 6; i++) c[a[i]] = i; return c;
}
Perm conjugate(const Perm& sigma, const Perm& g) {
  return compose(compose(sigma, g), inverse(sigma));
}
Mat permMat(const Perm& p) {
  Mat M{}; for (auto& row : M) row.fill(0);
  for (int i = 0; i < 6; i++) M[p[i]][i] = 1;
  return M;
}

// Monomial count: proper 3-edge-colourings of the cubic bipartite
// multigraph with matchings id, alpha, gamma.  Choose colour-0
// matching M (a selection b_i with distinct rows f_{b_i}(i)); the
// complement is 2-regular, contributing 2^{components} colourings.
long long monomial_total(const Perm& alpha, const Perm& gamma) {
  int f[3][6];
  for (int i = 0; i < 6; i++) { f[0][i] = i; f[1][i] = alpha[i]; f[2][i] = gamma[i]; }
  long long valid = 0;
  for (int code = 0; code < 729; code++) {
    int c = code, b[6], seen = 0;
    bool ok = true;
    for (int i = 0; i < 6; i++) {
      b[i] = c % 3; c /= 3;
      int r = f[b[i]][i];
      if (seen >> r & 1) ok = false;
      seen |= 1 << r;
    }
    if (!ok) continue;
    int parent[12];
    iota(parent, parent + 12, 0);
    function<int(int)> find = [&](int x) {
      return parent[x] == x ? x : parent[x] = find(parent[x]);
    };
    for (int i = 0; i < 6; i++)
      for (int bb = 0; bb < 3; bb++) if (bb != b[i]) {
        int u = find(i), v = find(6 + f[bb][i]);
        if (u != v) parent[u] = v;
      }
    int comp = 0;
    for (int s = 0; s < 12; s++) if (find(s) == s) comp++;
    valid += 1LL << comp;
  }
  return valid;
}

struct ClassResult {
  long long configs = 0;
  long long mn = (long long)4e18;
  map<long long, long long> hist;
  void add(long long t) {
    configs++; mn = min(mn, t); hist[t]++;
  }
  void merge(const ClassResult& o) {
    configs += o.configs; mn = min(mn, o.mn);
    for (auto& kv : o.hist) hist[kv.first] += kv.second;
  }
};

// Exact classes for one alpha representative.  Gamma runs over orbits
// under conjugation by centralizer(alpha); extra positions over
// orbits under the stabilizer of gamma (and of the first extra).
void exact_alpha(const Perm& alpha, const vector<Perm>& perms,
                 ClassResult& supp7, ClassResult& supp8,
                 ClassResult& both7) {
  vector<Perm> cent;
  for (auto sigma : perms)
    if (conjugate(sigma, alpha) == alpha) cent.push_back(sigma);
  Mat A = permMat(alpha);
  set<Perm> gseen;
  for (auto gamma : perms) if (!gseen.count(gamma)) {
    for (auto sigma : cent) gseen.insert(conjugate(sigma, gamma));
    vector<Perm> stab;
    for (auto sigma : cent)
      if (conjugate(sigma, gamma) == gamma) stab.push_back(sigma);
    Mat Cbase = permMat(gamma);
    vector<pair<int, int>> posC, posA;
    for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++) {
      if (gamma[c] != r) posC.push_back({r, c});
      if (alpha[c] != r) posA.push_back({r, c});
    }
    require(posC.size() == 30 && posA.size() == 30, "extra positions");

    // One-side supp(C) = 7: one extra entry, value normalised to 1
    // by scaling column c of C.
    {
      set<pair<int, int>> eseen;
      for (auto [r, c] : posC) if (!eseen.count({r, c})) {
        for (auto sigma : stab) eseen.insert({sigma[r], sigma[c]});
        Mat C = Cbase; C[r][c] = 1;
        if (invertible(C)) supp7.add(total(A, C));
      }
      require(eseen.size() == 30, "supp7 extra coverage");
    }
    // One-side supp(C) = 8: two extra entries.  Values normalised by
    // column scaling: both 1 if in distinct columns; ratio in
    // {1,2} if in the same column (ratio 2 is its own inverse).
    {
      struct Cfg {
        int r1, c1, r2, c2, ratio;
        bool operator<(Cfg const& o) const {
          return tie(r1, c1, r2, c2, ratio) <
                 tie(o.r1, o.c1, o.r2, o.c2, o.ratio);
        }
      };
      set<Cfg> eseen;
      for (int a = 0; a < 30; a++) for (int b = a + 1; b < 30; b++) {
        int ratios = (posC[a].second == posC[b].second) ? 2 : 1;
        for (int ratio = 1; ratio <= ratios; ratio++) {
          Cfg cfg{posC[a].first, posC[a].second,
                  posC[b].first, posC[b].second, ratio};
          if (eseen.count(cfg)) continue;
          for (auto sigma : stab) {
            pair<int, int> p1{sigma[cfg.r1], sigma[cfg.c1]};
            pair<int, int> p2{sigma[cfg.r2], sigma[cfg.c2]};
            if (p2 < p1) swap(p1, p2);
            eseen.insert({p1.first, p1.second, p2.first, p2.second,
                          cfg.ratio});
          }
          Mat C = Cbase;
          C[cfg.r1][cfg.c1] = 1;
          C[cfg.r2][cfg.c2] = ratio;
          if (invertible(C)) supp8.add(total(A, C));
        }
      }
      require(eseen.size() == 495, "supp8 extra coverage");
    }
    // Both supp = 7: extra in A (orbit under stab), then extra in C
    // (orbit under stabilizer of the A extra).
    {
      set<pair<int, int>> eseen;
      for (auto [ra, ca] : posA) if (!eseen.count({ra, ca})) {
        for (auto sigma : stab) eseen.insert({sigma[ra], sigma[ca]});
        vector<Perm> stab2;
        for (auto sigma : stab)
          if (sigma[ra] == ra && sigma[ca] == ca) stab2.push_back(sigma);
        Mat A2 = A; A2[ra][ca] = 1;
        if (!invertible(A2)) continue;
        set<pair<int, int>> fseen;
        for (auto [r, c] : posC) if (!fseen.count({r, c})) {
          for (auto sigma : stab2) fseen.insert({sigma[r], sigma[c]});
          Mat C = Cbase; C[r][c] = 1;
          if (invertible(C)) both7.add(total(A2, C));
        }
        require(fseen.size() == 30, "both7 extraC coverage");
      }
      require(eseen.size() == 30, "both7 extraA coverage");
    }
  }
  require(gseen.size() == 720, "gamma orbit coverage");
}

long long neighbour_total(const Mat& A, const Mat& C, const int detv[729],
                          int m, int r, int c, int v, int detv2[729]) {
  memcpy(detv2, detv, sizeof(int) * 729);
  Mat A2 = A, C2 = C;
  (m == 1 ? A2 : C2)[r][c] = v;
  for (int s = 0; s < 729; s++) if (dig[s][c] == m) {
    int S[6], ns = 0;
    bool inT[6] = {0};
    for (int i = 0; i < 6; i++) {
      if (dig[s][i]) S[ns++] = i; else inT[i] = true;
    }
    int rows[6], nr = 0;
    for (int rr = 0; rr < 6; rr++) if (!inT[rr]) rows[nr++] = rr;
    int M[6][6];
    for (int j = 0; j < ns; j++) {
      int i = S[j];
      for (int q = 0; q < ns; q++) {
        int rr = rows[q];
        M[q][j] = dig[s][i] == 1 ? A2[rr][i] : C2[rr][i];
      }
    }
    detv2[s] = ns ? detsmall(M, ns) : 1;
  }
  if (detv2[364] == 0 || detv2[728] == 0) return -1;
  return total_from_detv(detv2);
}

int main() {
  for (int s = 0; s < 729; s++) {
    int t = s;
    for (int i = 0; i < 6; i++) { dig[s][i] = t % 3; t /= 3; }
  }
  for (int s = 0; s < 729; s++)
    for (int m = 0; m < 64; m++) {
      int tc = 0, uc = 0, mult = 1;
      for (int i = 0; i < 6; i++) {
        int a = dig[s][i];
        int b = (a + 1 + ((m >> i) & 1)) % 3;
        int u = 3 - a - b;
        tc += b * mult; uc += u * mult; mult *= 3;
      }
      tcode[s][m] = tc; ucode[s][m] = uc;
    }

  mt19937 rng(20261222);

  // Controls: certificate, boundary, singular falsifier.
  Mat certA = parse("100121;202012;211211;000021;000002;001011;");
  Mat certC = parse("002200;200001;101011;220000;020000;220100;");
  require(invertible(certA) && invertible(certC), "cert invertible");
  require(total(certA, certC) == 48, "cert total 48");
  Mat I{}; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) I[i][j] = (i == j);
  require(total(I, I) == 46656, "identical bases total");
  Mat Csing = parse("112000;001000;111110;021002;222000;202000;");
  require(!invertible(Csing), "singular trap detected");
  printf("controls: cert total 48, identical 46656, singular trap rejected\n");

  // Permutations and alpha cycle-type representatives.
  vector<Perm> perms;
  Perm p0 = {0, 1, 2, 3, 4, 5};
  do { perms.push_back(p0); } while (next_permutation(p0.begin(), p0.end()));
  vector<Perm> alphaReps;
  {
    set<Perm> seen;
    for (auto alpha : perms) if (!seen.count(alpha)) {
      alphaReps.push_back(alpha);
      for (auto sigma : perms) seen.insert(conjugate(sigma, alpha));
    }
  }
  require(alphaReps.size() == 11, "11 cycle types");

  // Conjugation invariance spot checks (direct count both sides).
  for (int trial = 0; trial < 30; trial++) {
    auto alpha = perms[rng() % 720];
    auto gamma = perms[rng() % 720];
    auto sigma = perms[rng() % 720];
    long long t1 = total(permMat(alpha), permMat(gamma));
    long long t2 = total(permMat(conjugate(sigma, alpha)),
                         permMat(conjugate(sigma, gamma)));
    require(t1 == t2, "conjugation invariance");
    require(t1 == monomial_total(alpha, gamma), "matching formula");
  }
  printf("conjugation invariance + matching formula: 30 spot checks\n");

  // Monomial exhaustive: alpha reps x all gamma, weighted by
  // conjugacy class size 720 / |centralizer(alpha)|.
  {
    map<long long, long long> hist;
    long long mn = (long long)4e18;
    for (auto alpha : alphaReps) {
      int cent = 0;
      for (auto sigma : perms)
        if (conjugate(sigma, alpha) == alpha) cent++;
      long long weight = 720 / cent;
      for (auto gamma : perms) {
        long long t = monomial_total(alpha, gamma);
        hist[t] += weight;
        mn = min(mn, t);
      }
    }
    map<long long, long long> expected = {
        {48, 27720}, {72, 43200}, {96, 171360}, {144, 760},
        {192, 171360}, {216, 2592}, {288, 29040}, {576, 59922},
        {864, 1800}, {1728, 9675}, {2592, 40}, {5184, 885},
        {15552, 45}, {46656, 1}};
    require(hist == expected, "monomial histogram");
    require(mn == 48, "monomial min total 48");
    printf("monomial exhaustive (518400 pairs): min total 48, "
           "27720 extremal pairs\n");
  }

  // Exact support classes, parallel over alpha representatives.
  {
    int n = alphaReps.size();
    vector<ClassResult> s7(n), s8(n), b7(n);
    vector<thread> threads;
    for (int i = 0; i < n; i++)
      threads.emplace_back([&, i]() {
        exact_alpha(alphaReps[i], perms, s7[i], s8[i], b7[i]);
      });
    for (auto& th : threads) th.join();
    ClassResult supp7, supp8, both7;
    for (int i = 0; i < n; i++) {
      supp7.merge(s7[i]); supp8.merge(s8[i]); both7.merge(b7[i]);
    }
    printf("A monomial, supp(C)=7: %lld orbit configs, min total %lld\n",
           supp7.configs, supp7.mn);
    printf("A monomial, supp(C)=8: %lld orbit configs, min total %lld\n",
           supp8.configs, supp8.mn);
    printf("supp(A)=supp(C)=7: %lld orbit configs, min total %lld\n",
           both7.configs, both7.mn);
    require(supp7.configs == 22332 && supp7.mn == 48, "supp7 exact");
    require(supp8.configs == 350752 && supp8.mn == 48, "supp8 exact");
    require(both7.configs == 655656 && both7.mn == 48, "both7 exact");
    require(supp7.hist[48] == 1155 && supp8.hist[48] == 18510 &&
            both7.hist[48] == 33532, "extremal orbit config counts");
  }

  // Exact Hamming-distance-<=2 neighbourhood of the certificate.
  {
    long long mn = (long long)4e18, invertibleCount = 0;
    // Single-entry changes.
    for (int m = 0; m < 2; m++)
      for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++)
        for (int v = 0; v < 3; v++) {
          Mat A = certA, C = certC;
          if (v == (m == 0 ? A : C)[r][c]) continue;
          (m == 0 ? A : C)[r][c] = v;
          if (!invertible(A) || !invertible(C)) continue;
          invertibleCount++;
          mn = min(mn, total(A, C));
        }
    // Two-entry changes at distinct positions.
    struct Pos { int m, r, c; };
    vector<Pos> positions;
    for (int m = 0; m < 2; m++)
      for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++)
        positions.push_back({m, r, c});
    for (int a = 0; a < 72; a++) for (int b = a + 1; b < 72; b++)
      for (int va = 0; va < 3; va++) for (int vb = 0; vb < 3; vb++) {
        Mat A = certA, C = certC;
        auto pa = positions[a], pb = positions[b];
        if (va == (pa.m == 0 ? A : C)[pa.r][pa.c]) continue;
        if (vb == (pb.m == 0 ? A : C)[pb.r][pb.c]) continue;
        (pa.m == 0 ? A : C)[pa.r][pa.c] = va;
        (pb.m == 0 ? A : C)[pb.r][pb.c] = vb;
        if (!invertible(A) || !invertible(C)) continue;
        invertibleCount++;
        mn = min(mn, total(A, C));
      }
    printf("cert Hamming<=2 neighbourhood: %lld invertible configs, "
           "min total %lld\n", invertibleCount, mn);
    require(mn == 48, "neighbourhood min 48");
  }

  // Simulated annealing + elite crossover search below 48.
  {
    const int restarts = 24, steps = 6000;
    long long globalBest = (long long)4e18;
    map<long long, int> hist;
    vector<pair<Mat, Mat>> elites;
    mt19937 srng(999);
    for (int restart = 0; restart < restarts; restart++) {
      auto sparse = [&](int extra) {
        Mat M{};
        vector<int> pp = {0, 1, 2, 3, 4, 5};
        shuffle(pp.begin(), pp.end(), srng);
        for (auto& row : M) row.fill(0);
        for (int i = 0; i < 6; i++) M[pp[i]][i] = 1 + srng() % 2;
        for (int t = 0; t < extra; t++) M[srng() % 6][srng() % 6] = srng() % 3;
        return M;
      };
      Mat A, C;
      int extra = (restart * 7) % 24;
      do { A = sparse(extra); } while (!invertible(A));
      do { C = sparse(extra); } while (!invertible(C));
      int detv[729];
      detv_all(A, C, detv);
      long long cur = total_from_detv(detv), best = cur;
      Mat bestA = A, bestC = C;
      for (int step = 0; step < steps; step++) {
        double temp = 40.0 * pow(0.001, (double)step / steps) + 0.5;
        int m = 1 + srng() % 2, r = srng() % 6, c = srng() % 6;
        int old = (m == 1 ? A : C)[r][c];
        int v = (old + 1 + srng() % 2) % 3;
        int detv2[729];
        long long sc = neighbour_total(A, C, detv, m, r, c, v, detv2);
        if (sc < 0) continue;
        if (sc <= cur ||
            uniform_real_distribution<double>(0, 1)(srng) <
                exp(-(sc - cur) / temp)) {
          (m == 1 ? A : C)[r][c] = v;
          memcpy(detv, detv2, sizeof(detv));
          cur = sc;
          if (cur < best) {
            best = cur; bestA = A; bestC = C;
            require(best >= 48, "annealing found below 48");
          }
        }
      }
      hist[best]++;
      globalBest = min(globalBest, best);
      if (best == 48 && elites.size() < 50)
        elites.push_back({bestA, bestC});
    }
    printf("annealing %d restarts x %d steps: best total %lld, "
           "elites %zu\n", restarts, steps, globalBest, elites.size());
    require(globalBest == 48, "annealing reaches 48, none below");
    require(elites.size() >= 10, "elite pool");
    long long genBest = globalBest;
    int genTrials = 0;
    for (int trial = 0; trial < 5000 && elites.size() >= 2; trial++) {
      auto e1 = elites[srng() % elites.size()];
      auto e2 = elites[srng() % elites.size()];
      Mat A, C;
      int mode = srng() % 3;
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
        if (mode == 0) {
          A[i][j] = (srng() % 2 ? e1.first : e2.first)[i][j];
          C[i][j] = (srng() % 2 ? e1.second : e2.second)[i][j];
        } else if (mode == 1) {
          A[i][j] = (i < 3 ? e1.first : e2.first)[i][j];
          C[i][j] = (i < 3 ? e1.second : e2.second)[i][j];
        } else {
          A[i][j] = (j < 3 ? e1.first : e2.first)[i][j];
          C[i][j] = (j < 3 ? e1.second : e2.second)[i][j];
        }
      }
      if (!invertible(A) || !invertible(C)) continue;
      genTrials++;
      genBest = min(genBest, total(A, C));
      require(genBest >= 48, "genetic found below 48");
    }
    printf("elite crossover: %d invertible trials, best total %lld\n",
           genTrials, genBest);
    require(genBest == 48, "genetic best 48");
  }

  printf("ALL FLOOR42 C++ CHECKS PASSED\n");
  return 0;
}
