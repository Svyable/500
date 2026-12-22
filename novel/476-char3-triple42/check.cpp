// Atlas 476 char 3: triple-rigidity hill-climb over F_3.
// Objective: number of nonconstant triple repartitions pi in (S_3)^6
// with all three new-basis determinants nonzero, for bases I, A, C.
// A triple-rigid triple would have objective 0.  Deterministic
// simulated annealing from sparse near-monomial starts; exact
// integer arithmetic mod 3 throughout.
//
// Falsifier control baked in: det6mod3 normalises the pivot mod 3
// before inverting.  An earlier prototype inverted the unnormalised
// pivot representative (e.g. -2, which is 1 mod 3) and reported
// spurious objective 0 with a singular basis; the singular-trap
// certificate below is asserted singular by the corrected code, and
// every hill-climb state is asserted invertible before scoring.
#include <bits/stdc++.h>
using namespace std;

static void require(bool ok, const char* msg) {
  if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
}

int det6mod3(int a[6][6]) {
  int d = 1;
  for (int c = 0; c < 6; c++) {
    int piv = -1;
    for (int r = c; r < 6; r++) if (a[r][c] % 3) { piv = r; break; }
    if (piv < 0) return 0;
    if (piv != c) { for (int j = 0; j < 6; j++) swap(a[piv][j], a[c][j]); d = -d; }
    int pc = ((a[c][c] % 3) + 3) % 3;
    int inv = (pc == 1 ? 1 : 2);
    d *= pc;
    for (int r = c + 1; r < 6; r++) if (a[r][c]) {
      int f = ((a[r][c] % 3) + 3) % 3 * inv % 3;
      for (int j = c; j < 6; j++) a[r][j] = (a[r][j] - f * a[c][j]) % 3;
    }
  }
  d %= 3; if (d < 0) d += 3;
  return d;
}

using Mat = array<array<int, 6>, 6>;
static int dig[729][6];

// Nonconstant valid repartitions.  Caller asserts A, C invertible,
// so the 6 constant repartitions are valid and subtracted.
long long tripleCount(const Mat& A, const Mat& C) {
  static int detv[729];
  for (int s = 0; s < 729; s++) {
    int M[6][6];
    for (int i = 0; i < 6; i++) {
      int src = dig[s][i];
      for (int r = 0; r < 6; r++)
        M[r][i] = src == 0 ? (r == i) : src == 1 ? A[r][i] : C[r][i];
    }
    detv[s] = det6mod3(M);
  }
  long long cnt = 0;
  for (int s0 = 0; s0 < 729; s0++) if (detv[s0])
    for (int s1 = 0; s1 < 729; s1++) if (detv[s1]) {
      int s2 = 0, mult = 1; bool ok = true;
      for (int i = 0; i < 6; i++) {
        int a = dig[s0][i], b = dig[s1][i];
        if (a == b) { ok = false; break; }
        s2 += (3 - a - b) * mult; mult *= 3;
      }
      if (ok && detv[s2]) cnt++;
    }
  return cnt - 6;
}

bool invertible(const Mat& A) {
  int M[6][6];
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = A[i][j];
  return det6mod3(M) != 0;
}

Mat parse(const char* s) {
  Mat A{}; int k = 0;
  for (int i = 0; i < 6; i++) { for (int j = 0; j < 6; j++) A[i][j] = s[k++] - '0'; k++; }
  return A;
}

int support(const Mat& A) {
  int s = 0;
  for (auto& row : A) for (int x : row) if (x) s++;
  return s;
}

int main() {
  for (int s = 0; s < 729; s++) {
    int t = s;
    for (int i = 0; i < 6; i++) { dig[s][i] = t % 3; t /= 3; }
  }
  mt19937 rng(987654);

  // Certificate: non-monomial triple attaining 42 (found by the
  // hill-climb below in prototyping; replayed exactly here).
  Mat A = parse("100121;202012;211211;000021;000002;001011;");
  Mat C = parse("002200;200001;101011;220000;020000;220100;");
  require(invertible(A) && invertible(C), "certificate invertible");
  require(support(A) > 6 && support(C) > 6, "certificate non-monomial");
  long long cert = tripleCount(A, C);
  printf("certificate nonconstant valid = %lld (support A=%d C=%d)\n",
         cert, support(A), support(C));
  require(cert == 42, "certificate count 42");

  // Boundary control: identical bases, every repartition valid.
  Mat I{}; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) I[i][j] = (i == j);
  long long ident = tripleCount(I, I);
  printf("identical bases nonconstant valid = %lld\n", ident);
  require(ident == 46656 - 6, "identical count");

  // Falsifier control: singular trap.  This C is singular; the
  // unnormalised-pivot prototype scored it as a rigid triple.
  Mat Csing = parse("112000;001000;111110;021002;222000;202000;");
  require(!invertible(Csing), "singular trap detected");

  // Monomial sample: minimum observed over 2000 seeded pairs.
  long long monoMin = LLONG_MAX;
  for (int t = 0; t < 2000; t++) {
    auto permMat = [&]() {
      Mat M{}; vector<int> p = {0,1,2,3,4,5};
      shuffle(p.begin(), p.end(), rng);
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = 0;
      for (int i = 0; i < 6; i++) M[p[i]][i] = 1;
      return M;
    };
    monoMin = min(monoMin, tripleCount(permMat(), permMat()));
  }
  printf("monomial sample (2000) min nonconstant valid = %lld\n", monoMin);
  require(monoMin == 42, "monomial sample min 42");

  // Hill-climb: sparse near-monomial starts, entry / row / column
  // mutations, invertibility asserted before scoring.
  for (int restart = 0; restart < 4; restart++) {
    auto sparse = [&]() {
      Mat M{}; vector<int> p = {0,1,2,3,4,5};
      shuffle(p.begin(), p.end(), rng);
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = 0;
      for (int i = 0; i < 6; i++) M[p[i]][i] = 1 + (int)(rng() % 2);
      for (int t = 0; t < 14; t++) M[rng() % 6][rng() % 6] = rng() % 3;
      return M;
    };
    Mat X, Y;
    do { X = sparse(); } while (!invertible(X));
    do { Y = sparse(); } while (!invertible(Y));
    long long cur = tripleCount(X, Y), best = cur;
    double temp = 60;
    for (int step = 0; step < 6000; step++) {
      Mat X2 = X, Y2 = Y;
      Mat& M = (rng() % 2 ? X2 : Y2);
      int kind = rng() % 3;
      if (kind == 0) {
        int i = rng() % 6, j = rng() % 6;
        M[i][j] = (M[i][j] + 1 + (int)(rng() % 2)) % 3;
      } else if (kind == 1) {
        int i = rng() % 6, j = rng() % 6; if (i == j) continue;
        int cc = 1 + rng() % 2;
        for (int k = 0; k < 6; k++) M[i][k] = (M[i][k] + cc * M[j][k]) % 3;
      } else {
        int i = rng() % 6, j = rng() % 6; if (i == j) continue;
        int cc = 1 + rng() % 2;
        for (int k = 0; k < 6; k++) M[k][i] = (M[k][i] + cc * M[k][j]) % 3;
      }
      if (!invertible(X2) || !invertible(Y2)) continue;
      long long s = tripleCount(X2, Y2);
      if (s <= cur ||
          uniform_real_distribution<double>(0, 1)(rng) < exp(-(s - cur) / temp)) {
        X = X2; Y = Y2; cur = s; best = min(best, s);
      }
      temp *= 0.99985;
      if (best == 0) break;
    }
    printf("hill restart %d best nonconstant valid = %lld\n", restart, best);
    require(best > 0, "no triple-rigid triple found");
    require(best % 6 == 0, "count divisible by 6 (label action)");
    require(best <= 42, "hill-climb reaches 42");
  }
  printf("ALL C++ CHECKS PASSED\n");
  return 0;
}
