// Atlas 476 char 3 rigid covers: exact exhaustive controls.
//  (1) GL_3(F_3) pair-rigid classification counts.
//  (2) Monomial triple repartitions at rank 6: all (sigma,tau) in S_6^2,
//      count triple-rigid triples (no nonconstant repartition with all
//      three determinants nonzero).  Bases are I, P_sigma, P_tau; a
//      repartition assigns each colour i a bijection pi_i : {0,1,2} ->
//      {0,1,2} (source basis feeding new basis k); new basis k has
//      columns e_{row(i, pi_i(k))}, determinant nonzero iff the six
//      row indices are distinct.  DP over colours with used-row masks.
// Exact integer arithmetic only; deterministic; no randomness.
#include <cstdio>
#include <cstdlib>
#include <array>
#include <set>
#include <tuple>
#include <vector>
#include <algorithm>

static void require(bool ok, const char* msg) {
  if (!ok) { std::fprintf(stderr, "FAIL: %s\n", msg); std::exit(1); }
}

static int det3mod(const int A[3][3], int p) {
  int d = A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
        - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
        + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]);
  d %= p; if (d < 0) d += p; return d;
}

int main() {
  // ---- (1) GL_3(F_3) pair-rigid exhaustive ----
  long long gl = 0, rigid = 0;
  long long diagpat[8] = {0}, supp[10] = {0};
  for (int code = 0; code < 19683; ++code) {  // 3^9
    int A[3][3]; int c = code;
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) { A[i][j] = c % 3; c /= 3; }
    if (det3mod(A, 3) == 0) continue;
    ++gl;
    bool rig = true;
    // proper nonempty S: singletons and pairs (complements of each other)
    for (int i = 0; i < 3 && rig; ++i) {
      int idx[2], t = 0;
      for (int j = 0; j < 3; ++j) if (j != i) idx[t++] = j;
      int minor = (A[idx[0]][idx[0]]*A[idx[1]][idx[1]]
                 - A[idx[0]][idx[1]]*A[idx[1]][idx[0]]) % 3;
      if (A[i][i] * minor % 3 != 0) rig = false;
    }
    if (rig) {
      ++rigid;
      int dp = (A[0][0]?4:0) + (A[1][1]?2:0) + (A[2][2]?1:0);
      ++diagpat[dp];
      int s = 0; for (auto& row : A) for (int x : row) if (x) ++s;
      ++supp[s];
    }
  }
  std::printf("GL3(F3): |GL|=%lld pair-rigid=%lld\n", gl, rigid);
  std::printf("  diagonal patterns (bits d0d1d2):");
  for (int i = 0; i < 8; ++i) std::printf(" %d:%lld", i, diagpat[i]);
  std::printf("\n  support sizes:");
  for (int i = 0; i < 10; ++i) if (supp[i]) std::printf(" %d:%lld", i, supp[i]);
  std::printf("\n");
  require(gl == 11232, "GL3 order");
  require(rigid == 1808, "GL3 rigid count");
  require(diagpat[0] == 336 && diagpat[7] == 32, "GL3 diag extremes");
  require(supp[3] == 16, "GL3 monomial rigid = scaled 3-cycles");

  // ---- (2) monomial triple rank 6 exhaustive ----
  std::vector<std::array<int,6>> perms;
  std::array<int,6> p0 = {0,1,2,3,4,5};
  do { perms.push_back(p0); } while (std::next_permutation(p0.begin(), p0.end()));
  require((int)perms.size() == 720, "S6 size");
  const int bij[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  long long total = 0, triple_rigid = 0;
  for (auto sigma : perms) {
    for (auto tau : perms) {
      ++total;
      int rows[6][3];
      for (int i = 0; i < 6; ++i) { rows[i][0] = i; rows[i][1] = sigma[i]; rows[i][2] = tau[i]; }
      // state (mask0,mask1,mask2,constflag): constflag 0 = no colour yet,
      // 1..6 = all pi equal to bij[constflag-1] so far, 7 = nonconstant.
      std::set<std::tuple<int,int,int,int>> states, next;
      states.insert({0,0,0,0});
      for (int i = 0; i < 6 && !states.empty(); ++i) {
        next.clear();
        for (auto [m0,m1,m2,cf] : states) {
          int masks[3] = {m0,m1,m2};
          for (int bi = 0; bi < 6; ++bi) {
            int nm[3] = {m0,m1,m2}; bool ok = true;
            for (int k = 0; k < 3; ++k) {
              int r = rows[i][bij[bi][k]];
              if (nm[k] >> r & 1) { ok = false; break; }
              nm[k] |= 1 << r;
            }
            if (!ok) continue;
            int ncf = (cf == 0) ? bi + 1 : (cf == bi + 1 ? cf : 7);
            next.insert({nm[0],nm[1],nm[2],ncf});
          }
        }
        states.swap(next);
      }
      bool nonconst = false;
      for (auto& st : states) if (std::get<3>(st) == 7) nonconst = true;
      if (!nonconst) ++triple_rigid;
    }
  }
  std::printf("monomial triples rank6: total=%lld triple-rigid=%lld\n", total, triple_rigid);
  require(total == 518400, "monomial triple total");
  require(triple_rigid == 0, "no monomial triple is triple-rigid");
  std::printf("ALL C++ CHECKS PASSED\n");
  return 0;
}
