// Exhaustive B <= 1 neighbourhood exclusion around code32 (Atlas #399).
//
// Claim checked (computational label, not kernel-checked): no 32-set of
// length-ten ternary words with at most one bad triple (a triple with no
// rainbow coordinate) meets code32 in 26 or more words; equivalently,
// replacing d <= 6 words of code32 by outside words always leaves
// B >= 2.  The pruning step is exact and is proved in Lean
// (OtherBasin.lean, badPairs_le_one_of_mem_append): if R is the retained
// core and S the replacement words with badCount (R ++ S) <= 1, then
// badCount R <= 1 and every w in S satisfies badPairs w R <= 1 -
// badCount R.  So for each deletion set D with badCount (code32 \ D)
// <= 1 this program enumerates the candidate pool
//   { w not in code32 : badPairs w (code32 \ D) <= 1 - badCount R }
// exactly (subcube enumeration of blocking pairs, cross-checked against
// brute force in the self-test) and DFS-checks every choice of |D|
// pool words with exact incremental bad-triple accounting, pruning
// partial counts above 1.  No choice survives for d = 1..6.
//
// Self-tests (explicit checks, not assert): code32 has B = 2 with bad
// triples (9,14,17), (16,28,29); the subcube pool counts agree with
// brute force for three deletion masks; and a planted positive control
// (code32 with index 9 deleted, a 31-set with B = 1) is correctly
// reported as having a B <= 1 radius-one replacement, so the search
// can say yes.
//
// Usage: b1_neighborhood [dmax]   (default 6; OpenMP if compiled in)
#include <bits/stdc++.h>
using namespace std;

const int N = 10;          // word length
const int W = 59049;       // 3^10
int digW[W][N];
int pow3_[N + 1];

bool triff(int a, int b, int c) {
  for (int t = 0; t < N; t++) {
    int x = digW[a][t], y = digW[b][t], z = digW[c][t];
    if (x != y && y != z && x != z) return true;
  }
  return false;
}
int badCountVec(const vector<int>& v) {
  int B = 0, n = (int)v.size();
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      for (int k = j + 1; k < n; k++)
        if (!triff(v[i], v[j], v[k])) B++;
  return B;
}
[[noreturn]] void fail(const string& msg) {
  cerr << "FAIL: " << msg << "\n";
  exit(1);
}

struct Solver {
  vector<int> code;
  int M;
  vector<char> inCode;
  vector<array<int, 3>> bad;                 // bad triples by index
  vector<vector<vector<int>>> pairList;      // pairList[a][b]: words w
                                             // with !triff(w, code[a], code[b])
  vector<short> Fall;                        // blocking pairs in full code
  atomic<long long> poolTot{0}, poolMax{0}, dfsNodes{0};
  atomic<int> found{0};

  explicit Solver(vector<int> c) : code(move(c)) {
    M = (int)code.size();
    inCode.assign(W, 0);
    for (int w : code) inCode[w] = 1;
    for (int i = 0; i < M; i++)
      for (int j = i + 1; j < M; j++)
        for (int k = j + 1; k < M; k++)
          if (!triff(code[i], code[j], code[k])) bad.push_back({i, j, k});
    pairList.assign(M, vector<vector<int>>(M));
    Fall.assign(W, 0);
    for (int a = 0; a < M; a++)
      for (int b = a + 1; b < M; b++) {
        int j = code[a], k = code[b];
        int opts[N][3], nopt[N];
        for (int t = 0; t < N; t++) {
          int x = digW[j][t], y = digW[k][t];
          if (x == y) {
            opts[t][0] = 0; opts[t][1] = 1; opts[t][2] = 2; nopt[t] = 3;
          } else {
            int third = 3 - x - y, o = 0;
            for (int s = 0; s < 3; s++) if (s != third) opts[t][o++] = s;
            nopt[t] = 2;
          }
        }
        int idx[N] = {0};
        while (true) {
          int w = 0;
          for (int t = 0; t < N; t++) w += opts[t][idx[t]] * pow3_[t];
          pairList[a][b].push_back(w);
          Fall[w]++;
          int t = 0;
          while (t < N) {
            if (++idx[t] < nopt[t]) break;
            idx[t] = 0; t++;
          }
          if (t == N) break;
        }
      }
  }

  // f[w] = badPairs w R for R = code minus deletion mask Dmask.
  void poolCounts(unsigned Dmask, vector<short>& f) const {
    f = Fall;
    for (int a = 0; a < M; a++)
      for (int b = a + 1; b < M; b++)
        if ((Dmask >> a & 1u) || (Dmask >> b & 1u))
          for (int w : pairList[a][b]) f[w]--;
  }

  void dfs(const vector<int>& R, const vector<int>& pool, int start,
           int depth, int d, vector<int>& sel, int curB) {
    if (found.load()) return;
    if (depth == d) {
      if (curB <= 1) found = 1;
      return;
    }
    for (int i = start; i <= (int)pool.size() - (d - depth); i++) {
      int w = pool[i], add = 0;
      for (size_t a = 0; a < R.size() && curB + add <= 1; a++)
        for (size_t b = a + 1; b < R.size(); b++)
          if (!triff(w, R[a], R[b])) add++;
      for (int u : sel)
        for (int x : R)
          if (!triff(w, u, x)) add++;
      for (size_t a = 0; a < sel.size(); a++)
        for (size_t b = a + 1; b < sel.size(); b++)
          if (!triff(w, sel[a], sel[b])) add++;
      dfsNodes++;
      if (curB + add <= 1) {
        sel.push_back(w);
        dfs(R, pool, i + 1, depth + 1, d, sel, curB + add);
        sel.pop_back();
      }
    }
  }

  // Exhaustive radius-d search.  Returns found flag; prints one line.
  int run(int d, bool quiet = false) {
    vector<unsigned> masks;
    vector<int> badRs;
    vector<int> comb(d);
    iota(comb.begin(), comb.end(), 0);
    while (true) {
      unsigned Dmask = 0;
      for (int i : comb) Dmask |= 1u << i;
      int badR = 0;
      for (auto& b : bad)
        if (!(Dmask >> b[0] & 1u) && !(Dmask >> b[1] & 1u) &&
            !(Dmask >> b[2] & 1u))
          badR++;
      if (badR <= 1) { masks.push_back(Dmask); badRs.push_back(badR); }
      int i = d - 1;
      while (i >= 0 && comb[i] == M - d + i) i--;
      if (i < 0) break;
      comb[i]++;
      for (int j = i + 1; j < d; j++) comb[j] = comb[j - 1] + 1;
    }
    poolTot = 0; poolMax = 0; dfsNodes = 0; found = 0;
#pragma omp parallel
    {
      vector<short> f(W);
#pragma omp for schedule(dynamic, 64)
      for (size_t mi = 0; mi < masks.size(); mi++) {
        if (found.load()) continue;
        unsigned Dmask = masks[mi];
        int badR = badRs[mi];
        poolCounts(Dmask, f);
        int thr = 1 - badR;
        vector<int> pool;
        for (int w = 0; w < W; w++)
          if (!inCode[w] && f[w] <= thr) pool.push_back(w);
        poolTot += (long long)pool.size();
        long long pm = poolMax.load();
        while ((long long)pool.size() > pm &&
               !poolMax.compare_exchange_weak(pm, (long long)pool.size())) {}
        if ((int)pool.size() >= d) {
          vector<int> R;
          for (int i = 0; i < M; i++)
            if (!(Dmask >> i & 1u)) R.push_back(code[i]);
          vector<int> sel;
          dfs(R, pool, 0, 0, d, sel, badR);
        }
      }
    }
    if (!quiet)
      printf("d=%d masks=%zu poolTot=%lld poolMax=%lld dfsNodes=%lld "
             "found=%d\n",
             d, masks.size(), poolTot.load(), poolMax.load(),
             dfsNodes.load(), found.load());
    fflush(stdout);
    return found.load();
  }
};

int main(int argc, char** argv) {
  int dmax = argc > 1 ? atoi(argv[1]) : 6;
  pow3_[0] = 1;
  for (int i = 1; i <= N; i++) pow3_[i] = pow3_[i - 1] * 3;
  for (int w = 0; w < W; w++) {
    int x = w;
    for (int t = 0; t < N; t++) { digW[w][t] = x % 3; x /= 3; }
  }
  vector<int> code32 = {243, 4237, 4424, 5522, 6795, 9061, 10385, 13725,
                        17206, 18328, 21770, 21990, 25561, 27044, 27654,
                        28920, 32490, 33639, 34559, 35472, 38458, 40405,
                        41690, 42472, 44466, 47920, 49186, 50667, 54085,
                        54120, 56063, 56868};
  if (badCountVec(code32) != 2) fail("code32 B != 2");
  Solver solver(code32);
  if (solver.bad.size() != 2 || solver.bad[0] != array<int, 3>{9, 14, 17} ||
      solver.bad[1] != array<int, 3>{16, 28, 29})
    fail("code32 bad triples");

  // Self-test: subcube pool counts vs brute force, three masks.
  for (unsigned Dmask : {1u << 5, (1u << 9) | (1u << 16), 0x3fu}) {
    vector<short> f(W);
    solver.poolCounts(Dmask, f);
    vector<int> R;
    for (int i = 0; i < 32; i++)
      if (!(Dmask >> i & 1u)) R.push_back(code32[i]);
    for (int w = 0; w < W; w++) {
      int brute = 0;
      for (size_t a = 0; a < R.size(); a++)
        for (size_t b = a + 1; b < R.size(); b++)
          if (!triff(w, R[a], R[b])) brute++;
      if (brute != f[w]) fail("pool count mismatch vs brute force");
    }
  }
  printf("self-test pool counts PASS\n");

  // Planted positive control: code32 minus index 9 is a 31-set with
  // B = 1; replacing index 14's word by 18328 keeps B = 1, so the
  // radius-one search on it must find a B <= 1 set.
  vector<int> planted;
  for (int i = 0; i < 32; i++)
    if (i != 9) planted.push_back(code32[i]);
  if (badCountVec(planted) != 1) fail("planted B != 1");
  Solver plantedSolver(planted);
  if (plantedSolver.run(1, true) != 1)
    fail("planted positive control not found");
  printf("self-test planted B<=1 control PASS\n");

  for (int d = 1; d <= dmax; d++)
    if (solver.run(d) != 0) fail("found B<=1 set (would be a theorem!)");
  printf("NO B<=1 32-set within deletion radius %d of code32\n", dmax);
  return 0;
}
