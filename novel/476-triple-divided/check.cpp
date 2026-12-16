// Exact coefficient checker for the triple-repartition signed count.
//
// F(B1,B2,B3) = sum_{pi in (S3)^6} (prod_i sgn pi_i) prod_k det M_k(pi),
// M_k(pi) column i = v^{(pi_i(k))}_i.  Normalising B1 = I, A = B1^{-1}B2,
// C = B1^{-1}B3, F is multilinear in the columns of A and of C:
//   F(I,A,C) = sum_{sigma,tau in S6} c_{sigma,tau}
//              prod_i A_{sigma(i),i} C_{tau(i),i},
// and c_{sigma,tau} = F(I, P_sigma, P_tau) for permutation matrices.
// This program recomputes c_{sigma,tau} from the definition for every
// conjugacy representative sigma (11 cycle types) and every tau in S6
// (7920 pairs; c is invariant under simultaneous conjugation, which the
// program also spot-checks), and verifies:
//   * c in {0, +48, -48} always (so F = 48 G, F/3 = 16 G);
//   * c != 0 only if ct(sigma), ct(tau), ct(sigma^{-1} tau) all lie in
//     S = {(2,2,2), (3,3), (4,2), (6)} (necessary, not sufficient);
//   * the value table by type triple is printed (some rows are mixed
//     {0, +-48}: the type triple does not determine c; e.g.
//     (3,3)|(3,3)|(3,3) is -48 except tau = sigma^2, where it is 0,
//     which is asserted as a control).
// Controls: sigma = id / tau = id / sigma = tau all give c = 0;
// the known pair sigma = 6-cycle, tau = sigma^{-1} gives c = -48.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using Perm6 = std::array<int, 6>;

static int sgn_perm(const std::vector<int>& p) {
  int s = 1, n = (int)p.size();
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      if (p[i] > p[j]) s = -s;
  return s;
}
static int sgn6(const Perm6& p) {
  return sgn_perm(std::vector<int>(p.begin(), p.end()));
}
static std::string cycle_type(const Perm6& p) {
  std::array<int, 6> seen{};
  std::vector<int> lens;
  for (int i = 0; i < 6; i++) if (!seen[i]) {
    int j = i, L = 0;
    while (!seen[j]) { seen[j] = 1; j = p[j]; L++; }
    lens.push_back(L);
  }
  std::sort(lens.begin(), lens.end(), std::greater<int>());
  std::string s;
  for (size_t i = 0; i < lens.size(); i++) {
    if (i) s += ",";
    s += std::to_string(lens[i]);
  }
  return s;
}
static Perm6 compose(const Perm6& a, const Perm6& b) {  // a after b
  Perm6 r;
  for (int i = 0; i < 6; i++) r[i] = a[b[i]];
  return r;
}
static Perm6 inverse(const Perm6& p) {
  Perm6 q;
  for (int i = 0; i < 6; i++) q[p[i]] = i;
  return q;
}

// c_{sigma,tau} from the definition: sum over pi in (S3)^6.
static long long coeff(const Perm6& sigma, const Perm6& tau,
                       const std::vector<std::array<int,3>>& s3,
                       const std::vector<int>& s3sgn) {
  long long total = 0;
  // pi encoded base 6: digit i = index in s3 of pi_i.
  for (int code = 0; code < 46656; code++) {
    int idx[6], tmp = code;
    for (int i = 0; i < 6; i++) { idx[i] = tmp % 6; tmp /= 6; }
    // rho_k(i) = f_i(pi_i(k)), f_i = (i, sigma(i), tau(i))
    int rho[3][6];
    for (int i = 0; i < 6; i++) {
      int f[3] = {i, sigma[i], tau[i]};
      for (int k = 0; k < 3; k++) rho[k][i] = f[s3[idx[i]][k]];
    }
    long long w = 1;
    bool ok = true;
    for (int k = 0; k < 3 && ok; k++) {
      int mask = 0;
      for (int i = 0; i < 6; i++) mask |= 1 << rho[k][i];
      if (mask != 63) { ok = false; break; }
      w *= sgn_perm(std::vector<int>(rho[k], rho[k] + 6));
    }
    if (!ok) continue;
    for (int i = 0; i < 6; i++) w *= s3sgn[idx[i]];
    total += w;
  }
  return total;
}

int main() {
  std::vector<std::array<int,3>> s3;
  std::array<int,3> base3 = {0,1,2};
  do { s3.push_back(base3); } while (std::next_permutation(base3.begin(), base3.end()));
  std::vector<int> s3sgn;
  for (auto& p : s3) s3sgn.push_back(sgn_perm({p[0],p[1],p[2]}));

  std::vector<Perm6> all6;
  Perm6 base6 = {0,1,2,3,4,5};
  do { all6.push_back(base6); } while (std::next_permutation(base6.begin(), base6.end()));

  // One representative sigma per cycle type.
  std::map<std::string, Perm6> reps;
  for (auto& p : all6) reps.emplace(cycle_type(p), p);
  if (reps.size() != 11) { printf("FAIL reps=%zu\n", reps.size()); return 1; }

  const std::set<std::string> S = {"2,2,2", "3,3", "4,2", "6"};
  std::map<std::tuple<std::string,std::string,std::string>, std::set<long long>> sign_table;
  long long checked = 0, support = 0;
  for (auto& [ct_s, sigma] : reps) {
    for (auto& tau : all6) {
      long long c = coeff(sigma, tau, s3, s3sgn);
      checked++;
      if (c != 0 && c != 48 && c != -48) {
        printf("FAIL c=%lld outside {0,+-48}\n", c); return 1;
      }
      std::string ct_t = cycle_type(tau);
      std::string ct_r = cycle_type(compose(inverse(sigma), tau));
      bool predicted = S.count(ct_s) && S.count(ct_t) && S.count(ct_r);
      if (c != 0 && !predicted) {
        printf("FAIL nonzero outside type set ct=(%s,%s,%s) c=%lld\n",
               ct_s.c_str(), ct_t.c_str(), ct_r.c_str(), c);
        return 1;
      }
      sign_table[{ct_s, ct_t, ct_r}].insert(c);
      if (ct_s == "3,3" && ct_t == "3,3" && ct_r == "3,3") {
        bool tau_is_sigma_sq = (tau == compose(sigma, sigma));
        if ((c == 0) != tau_is_sigma_sq) {
          printf("FAIL (3,3|3,3|3,3) zero iff tau=sigma^2 violated\n");
          return 1;
        }
      }
      if (c != 0) support++;
    }
  }
  printf("checked %lld (sigma-rep, tau) pairs; support %lld\n", checked, support);
  printf("value table c by (ct sigma, ct tau, ct sigma^-1 tau):\n");
  for (auto& [key, signs] : sign_table) {
    auto& [a,b,d] = key;
    if (*signs.begin() == 0) continue;
    printf("  (%s | %s | %s) ->", a.c_str(), b.c_str(), d.c_str());
    for (long long s : signs) printf(" %+lld", s);
    printf("\n");
    (void)a; (void)b; (void)d;
  }

  // Controls.
  Perm6 id = {0,1,2,3,4,5};
  Perm6 cyc = {1,2,3,4,5,0};
  if (coeff(id, cyc, s3, s3sgn) != 0) { printf("FAIL sigma=id control\n"); return 1; }
  if (coeff(cyc, id, s3, s3sgn) != 0) { printf("FAIL tau=id control\n"); return 1; }
  if (coeff(cyc, cyc, s3, s3sgn) != 0) { printf("FAIL sigma=tau control\n"); return 1; }
  long long known = coeff(cyc, inverse(cyc), s3, s3sgn);
  if (known != -48) { printf("FAIL known pair c=%lld != -48\n", known); return 1; }
  printf("controls PASS (id/tau=id/sigma=tau zero; 6-cycle vs inverse = -48)\n");

  // Simultaneous-conjugation invariance spot check (deterministic).
  Perm6 g = {2,0,4,1,5,3};
  for (int t = 0; t < 12; t++) {
    Perm6 sigma = all6[(t * 61) % 720], tau = all6[(t * 137 + 5) % 720];
    long long c1 = coeff(sigma, tau, s3, s3sgn);
    Perm6 s2 = compose(g, compose(sigma, inverse(g)));
    Perm6 t2 = compose(g, compose(tau, inverse(g)));
    long long c2 = coeff(s2, t2, s3, s3sgn);
    if (c1 != c2) { printf("FAIL conjugation invariance\n"); return 1; }
  }
  printf("conjugation invariance spot-check PASS\n");
  printf("ALL C++ CHECKS PASSED\n");
  return 0;
}
