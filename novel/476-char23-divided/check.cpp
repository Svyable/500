// Independent exact checker for the 476 char-2/3 divided-forms lane.
//
// Recomputes, from scratch:
//  1. the complete six-mark coefficient table (eleven cycle types) by
//     the board DP over column-symbol masks, with mark operators
//     E_{i,sigma(i)}; verifies gcd 64, the divided mod-2 pattern
//     (only 5+1 odd), and the mod-3 pattern (only 2^2 and 4 survive);
//  2. the five-mark table (seven types, including 3+2) and its gcd;
//  3. identical-bases squared placement sums S(a) by the Latin-square
//     DP for the patterns 001123 (nonzero mod 3), 000000 and 012345
//     (divisible by 3, negative controls);
//  4. E(a) nonzero counts over F_3 for identical / flag-adapted /
//     random / tensor-product / orbit bases (deterministic RNG), and
//     C5(a) nonzero counts over F_2 for identical / random bases;
//  5. the explicit C5 representative list used in Divided.lean
//     (72 lexicographic representatives of {sigma, sigma^{-1}}).
//
// Guards are explicit (no assert), so the checker is meaningful under
// any optimisation level.  Exit code 0 iff every check passes.
#include <bits/stdc++.h>
using namespace std;

static int failures = 0;
static void expect(bool ok, const string &msg) {
  if (!ok) {
    cerr << "FAIL: " << msg << "\n";
    failures++;
  } else {
    cout << "ok: " << msg << "\n";
  }
}

static int permSign(const array<int, 6> &p) {
  int inv = 0;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      if (p[i] > p[j]) inv++;
  return inv % 2 ? -1 : 1;
}
static vector<int> cycleType(const array<int, 6> &p) {
  vector<int> t;
  int seen[6] = {};
  for (int i = 0; i < 6; i++) {
    if (!seen[i]) {
      int j = i, l = 0;
      while (!seen[j]) { seen[j] = 1; j = p[j]; l++; }
      t.push_back(l);
    }
  }
  sort(t.rbegin(), t.rend());
  return t;
}
static vector<array<int, 6>> allPerms() {
  vector<array<int, 6>> P;
  array<int, 6> p = {0, 1, 2, 3, 4, 5};
  do { P.push_back(p); } while (next_permutation(p.begin(), p.end()));
  return P;
}

// Board DP: coefficient of the trace monomial for mark operators
// E_{i,v(i)} (i < m), identity elsewhere.  Rows are placement
// permutations p_i fixing i (marked rows); the symbol in column i is
// replaced by v(i); column symbols must be distinct; the sign is
// sign(p_i) times the column-determinant sign accumulated row by row.
static long long markCoeff(int m, const vector<int> &v,
                           const vector<array<int, 6>> &P) {
  unordered_map<unsigned long long, long long> cur, nxt;
  cur.reserve(65536);
  nxt.reserve(65536);
  cur[0] = 1;
  for (int row = 0; row < 6; row++) {
    nxt.clear();
    for (auto &kv : cur) {
      unsigned long long key = kv.first;
      long long val = kv.second;
      int mask[6];
      for (int j = 0; j < 6; j++) mask[j] = (key >> (6 * j)) & 63;
      for (auto &pp : P) {
        if (row < m && pp[row] != row) continue;
        int q[6];
        for (int j = 0; j < 6; j++) q[j] = (j == row && row < m) ? v[row] : pp[j];
        bool ok = true;
        int expo = 0;
        for (int j = 0; j < 6; j++) {
          if (mask[j] >> q[j] & 1) { ok = false; break; }
          expo += __builtin_popcount((unsigned)(mask[j] >> (q[j] + 1)));
        }
        if (!ok) continue;
        unsigned long long nk = key;
        for (int j = 0; j < 6; j++) nk |= 1ULL << (6 * j + q[j]);
        nxt[nk] += val * permSign(pp) * (expo % 2 ? -1 : 1);
      }
    }
    cur.swap(nxt);
  }
  long long tot = 0;
  for (auto &kv : cur) tot += kv.second;
  return tot;
}

// Identical-bases squared placement sum S(a): signed count of Latin
// squares with diagonal a (D(pi)^2 = 1 on Latin placements, sign is
// the product of row signs).
static long long squaredIdentical(const array<int, 6> &a,
                                  const vector<array<int, 6>> &P) {
  unordered_map<unsigned long long, long long> cur, nxt;
  cur[0] = 1;
  for (int row = 0; row < 6; row++) {
    nxt.clear();
    for (auto &kv : cur) {
      unsigned long long key = kv.first;
      long long val = kv.second;
      int mask[6];
      for (int j = 0; j < 6; j++) mask[j] = (key >> (6 * j)) & 63;
      for (auto &q : P) {
        if (q[row] != a[row]) continue;
        bool ok = true;
        for (int j = 0; j < 6; j++)
          if (mask[j] >> q[j] & 1) { ok = false; break; }
        if (!ok) continue;
        unsigned long long nk = key;
        for (int j = 0; j < 6; j++) nk |= 1ULL << (6 * j + q[j]);
        nxt[nk] += val * permSign(q);
      }
    }
    cur.swap(nxt);
  }
  long long tot = 0;
  for (auto &kv : cur) tot += kv.second;
  return tot;
}

// --- small matrices over F_p ---
using Mat = array<array<int, 6>, 6>;
static bool invertMod(Mat A, int p, Mat &inv) {
  int n = 6;
  int aug[6][12];
  for (int i = 0; i < n; i++)
    for (int j = 0; j < 2 * n; j++)
      aug[i][j] = j < n ? ((A[i][j] % p) + p) % p : (i == j - n ? 1 : 0);
  for (int c = 0; c < n; c++) {
    int piv = -1;
    for (int r = c; r < n; r++)
      if (aug[r][c] % p) { piv = r; break; }
    if (piv < 0) return false;
    for (int j = 0; j < 2 * n; j++) swap(aug[c][j], aug[piv][j]);
    int iv = 1;
    while ((aug[c][c] * iv) % p != 1) iv++;
    for (int j = 0; j < 2 * n; j++) aug[c][j] = aug[c][j] * iv % p;
    for (int r = 0; r < n; r++) {
      if (r != c && aug[r][c]) {
        int f = aug[r][c];
        for (int j = 0; j < 2 * n; j++)
          aug[r][j] = ((aug[r][j] - f * aug[c][j]) % p + p) % p;
      }
    }
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) inv[i][j] = aug[i][n + j];
  return true;
}
static Mat mulMod(const Mat &A, const Mat &B, int p) {
  Mat C{};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++) {
      int s = 0;
      for (int k = 0; k < 6; k++) s += A[i][k] * B[k][j];
      C[i][j] = ((s % p) + p) % p;
    }
  return C;
}

// Count labels a in [6]^6 with form(a) != 0 over F_p, where
// form(a) = sum_{(coeff,sigma) in terms} coeff * prod_i M_i,sigma(i)(a)
// and M_{i,j}(a) = (B_j^{-1} B_i)_{a_j,a_i}.
static long long formNonzeroCount(const vector<Mat> &B, int p,
                                  const vector<pair<int, array<int, 6>>> &terms) {
  Mat invB[6];
  for (int i = 0; i < 6; i++)
    if (!invertMod(B[i], p, invB[i])) return -1;
  // T[i][j][ai][aj]
  static int T[6][6][6][6];
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++) {
      Mat M = mulMod(invB[j], B[i], p);
      for (int ai = 0; ai < 6; ai++)
        for (int aj = 0; aj < 6; aj++) T[i][j][ai][aj] = M[aj][ai];
    }
  long long cnt = 0;
  int a[6];
  for (int code = 0; code < 46656; code++) {
    int x = code;
    for (int i = 0; i < 6; i++) { a[i] = x % 6; x /= 6; }
    int s = 0;
    for (auto &tm : terms) {
      int prod = tm.first;
      for (int i = 0; i < 6; i++)
        prod = prod * T[i][tm.second[i]][a[i]][a[tm.second[i]]];
      s += prod;
    }
    if (((s % p) + p) % p != 0) cnt++;
  }
  return cnt;
}

struct Rng {
  unsigned long long s;
  explicit Rng(unsigned long long seed) : s(seed) {}
  int next(int p) {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    return (int)((s >> 33) % (unsigned)p);
  }
};
static Mat randomBasis(int p, Rng &rng, bool upper = false) {
  while (true) {
    Mat M{};
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++) {
        if (upper && j < i) M[i][j] = 0;
        else if (upper && i == j) M[i][j] = 1 + rng.next(p - 1);
        else M[i][j] = rng.next(p);
      }
    Mat inv;
    if (invertMod(M, p, inv)) return M;
  }
}
static Mat identityMat() {
  Mat M{};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++) M[i][j] = i == j ? 1 : 0;
  return M;
}

int main() {
  auto P = allPerms();
  expect(P.size() == 720, "720 permutations");

  // 1. Complete six-mark table.
  vector<pair<string, vector<int>>> reps6 = {
      {"1^6", {0, 1, 2, 3, 4, 5}}, {"2", {1, 0, 2, 3, 4, 5}},
      {"3", {1, 2, 0, 3, 4, 5}},   {"2^2", {1, 0, 3, 2, 4, 5}},
      {"4", {1, 2, 3, 0, 4, 5}},   {"3+2", {1, 2, 0, 4, 3, 5}},
      {"5+1", {1, 2, 3, 4, 0, 5}}, {"2^3", {1, 0, 3, 2, 5, 4}},
      {"4+2", {1, 2, 3, 0, 5, 4}}, {"3^2", {1, 2, 0, 4, 5, 3}},
      {"6", {1, 2, 3, 4, 5, 0}}};
  vector<long long> expect6 = {1536, 1536, 0, -1024, 256, -1152,
                               576,  6144, 768, 5376, -384};
  vector<long long> table6;
  for (size_t i = 0; i < reps6.size(); i++) {
    long long c = markCoeff(6, reps6[i].second, P);
    table6.push_back(c);
    cout << "six-mark " << reps6[i].first << " = " << c << "\n";
    expect(c == expect6[i], "six-mark coefficient " + reps6[i].first);
  }
  long long g6 = 0;
  for (long long c : table6) g6 = gcd(g6, llabs(c));
  expect(g6 == 64, "six-mark gcd is 64 (not 128)");
  // Negative control: the old eight-representative sublist has gcd 128.
  long long gsub = 0;
  for (int idx : {0, 1, 2, 3, 4, 10, 9, 7}) gsub = gcd(gsub, llabs(table6[idx]));
  expect(gsub == 128, "old sublist gcd 128 (negative control)");
  vector<int> div2;
  for (long long c : table6) div2.push_back((int)(((c / 64) % 2 + 2) % 2));
  expect(div2 == vector<int>({0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0}),
         "divided mod-2 pattern: only 5+1 odd");
  expect(table6[7] / 64 == 96 && table6[7] / 64 % 2 == 0,
         "hafnian 2^3 divided coefficient 96 even");
  expect(table6[10] / 64 == -6 && table6[10] / 64 % 2 == 0,
         "6-cycle divided coefficient -6 even");
  vector<int> mod3;
  for (long long c : table6) mod3.push_back((int)(((c % 3) + 3) % 3));
  expect(mod3 == vector<int>({0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0}),
         "mod-3 pattern: only 2^2 (2) and 4 (1) survive");

  // 2. Five-mark table, including 3+2.
  vector<pair<string, vector<int>>> reps5 = {
      {"1^5", {0, 1, 2, 3, 4}}, {"2", {1, 0, 2, 3, 4}},
      {"3", {1, 2, 0, 3, 4}},   {"2^2", {1, 0, 3, 2, 4}},
      {"4", {1, 2, 3, 0, 4}},   {"3+2", {1, 2, 0, 4, 3}},
      {"5", {1, 2, 3, 4, 0}}};
  vector<long long> expect5 = {16896, 6144, -1536, -4608, 4608, 6144, 1536};
  long long g5 = 0;
  for (size_t i = 0; i < reps5.size(); i++) {
    long long c = markCoeff(5, reps5[i].second, P);
    cout << "five-mark " << reps5[i].first << " = " << c << "\n";
    expect(c == expect5[i], "five-mark coefficient " + reps5[i].first);
    g5 = gcd(g5, llabs(c));
  }
  expect(g5 == 1536, "five-mark gcd 1536");

  // 3. Squared identical-bases sums.
  expect(squaredIdentical({0, 0, 1, 1, 2, 3}, P) == -4096,
         "S(001123) identical = -4096");
  expect(squaredIdentical({0, 0, 0, 0, 0, 0}, P) == -276480,
         "S(000000) identical = -276480 (divisible by 3)");
  expect(squaredIdentical({0, 1, 2, 3, 4, 5}, P) == -1536,
         "S(012345) identical = -1536 (divisible by 3)");
  expect((-4096 % 3 + 3) % 3 == 2, "S(001123) nonzero mod 3");

  // 4. E / C5 nonzero counts.
  vector<pair<int, array<int, 6>>> Eterms, C5terms;
  for (auto &s : P) {
    auto t = cycleType(s);
    if (t == vector<int>({2, 2, 1, 1})) Eterms.push_back({2, s});
    if (t == vector<int>({4, 1, 1})) Eterms.push_back({1, s});
    if (t == vector<int>({5, 1})) C5terms.push_back({1, s});
  }
  expect(Eterms.size() == 135, "E terms 45+90=135");
  expect(C5terms.size() == 144, "C5 terms 144");
  vector<Mat> ident(6, identityMat());
  expect(formNonzeroCount(ident, 3, Eterms) == 16200,
         "E identical nonzero count 16200");
  expect(formNonzeroCount(ident, 2, C5terms) == 0,
         "C5 identical nonzero count 0 (symmetric transition)");
  Rng rng(42);
  for (int trial = 0; trial < 3; trial++) {
    vector<Mat> B;
    for (int i = 0; i < 6; i++) B.push_back(randomBasis(3, rng, true));
    long long c = formNonzeroCount(B, 3, Eterms);
    cout << "E flag trial " << trial << " nonzero " << c << "\n";
    expect(c == 16200, "E flag-adapted count 16200");
  }
  for (int trial = 0; trial < 3; trial++) {
    vector<Mat> B;
    for (int i = 0; i < 6; i++) B.push_back(randomBasis(3, rng));
    long long c = formNonzeroCount(B, 3, Eterms);
    cout << "E random F3 trial " << trial << " nonzero " << c << "\n";
    expect(c > 16200 && c < 46656, "E random count in (16200,46656)");
  }
  for (int trial = 0; trial < 3; trial++) {
    vector<Mat> B;
    for (int i = 0; i < 6; i++) B.push_back(randomBasis(2, rng));
    long long c = formNonzeroCount(B, 2, C5terms);
    cout << "C5 random F2 trial " << trial << " nonzero " << c << "\n";
    expect(c > 0 && c < 46656, "C5 random count positive");
  }
  // Tensor-product bases (dim 2 x dim 3) and orbit bases over F_3.
  for (int trial = 0; trial < 2; trial++) {
    vector<Mat> B;
    for (int i = 0; i < 6; i++) {
      // random 2x2 and 3x3 blocks, embedded via Kronecker product
      int A[2][2], D[3][3];
      while (true) {
        for (auto &row : A) for (int &x : row) x = rng.next(3);
        if ((A[0][0] * A[1][1] - A[0][1] * A[1][0]) % 3 != 0) break;
      }
      while (true) {
        for (auto &row : D) for (int &x : row) x = rng.next(3);
        int det = D[0][0] * (D[1][1] * D[2][2] - D[1][2] * D[2][1]) -
                  D[0][1] * (D[1][0] * D[2][2] - D[1][2] * D[2][0]) +
                  D[0][2] * (D[1][0] * D[2][1] - D[1][1] * D[2][0]);
        if (det % 3 != 0) break;
      }
      Mat M{};
      for (int r = 0; r < 6; r++)
        for (int c = 0; c < 6; c++)
          M[r][c] = A[r / 3][c / 3] * D[r % 3][c % 3] % 3;
      B.push_back(M);
    }
    long long c = formNonzeroCount(B, 3, Eterms);
    cout << "E tensor trial " << trial << " nonzero " << c << "\n";
    expect(c > 16200, "E tensor count above flag minimum");
  }
  for (int trial = 0; trial < 2; trial++) {
    Mat g = randomBasis(3, rng);
    vector<Mat> B;
    Mat cur = identityMat();
    for (int i = 0; i < 6; i++) { B.push_back(cur); cur = mulMod(g, cur, 3); }
    long long c = formNonzeroCount(B, 3, Eterms);
    cout << "E orbit trial " << trial << " nonzero " << c << "\n";
    expect(c > 16200, "E orbit count above flag minimum");
  }

  // 5. C5 representatives used in Divided.lean.
  int reps = 0;
  for (auto &s : P) {
    if (cycleType(s) != vector<int>({5, 1})) continue;
    array<int, 6> inv{};
    for (int i = 0; i < 6; i++) inv[s[i]] = i;
    if (s < inv) reps++;
    if (s == inv) {
      cerr << "FAIL: 5+1 permutation is an involution\n";
      failures++;
    }
  }
  expect(reps == 72, "72 C5 pair representatives");

  if (failures) {
    cerr << failures << " FAILURES\n";
    return 1;
  }
  cout << "ALL C++ CHECKS PASSED\n";
  return 0;
}
