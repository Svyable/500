#include <bits/stdc++.h>
using namespace std;
using ll = long long;
int P[8][8], X[28], Y[28], T[56], idx[256], F[56][3], M[28], deg[8], u, k,
    mc[256], ht[8], v[28], R[28], allowed[56], lo[56], cap[56], Q[56], c0, neg,
    surplus;
int ord[28], rp[8], remp[8], limit;
ll nodes[10];
vector<int> pc[28];
string orig;
void emit() {
  int qv[256] = {};
  for (int i = 0; i < 56; i++)
    qv[T[i]] = Q[i];
  for (int b = 1; b < 256; b *= 2)
    for (int y = 0; y < 256; y++)
      if (y & b)
        qv[y] += qv[y ^ b];
  for (int s = 0; s < 256; s++)
    if (abs(1 - __builtin_popcount(s) + mc[s] - qv[s]) > 1)
      return;
  nodes[5]++;
  cout << orig << ' ';
  for (int i : Q)
    cout << char('1' + i);
  cout << ' ' << surplus << '\n';
}
// Distribute the residual demands of one pair among its six possible triples.
void cover(int left, int cost) {
  nodes[3]++;
  if (!left) {
    nodes[4]++;
    emit();
    return;
  }
  int best = -1, num = 7;
  for (int j = 0; j < 28; j++)
    if (R[j]) {
      int n = 0, t = 0;
      for (int i : pc[j])
        if (allowed[i]) {
          int b = min({R[F[i][0]], R[F[i][1]], R[F[i][2]], allowed[i]});
          n += b > 0;
          t += b;
        }
      if (t < R[j])
        return;
      if (n < num)
        best = j, num = n;
    }
  if (best < 0)
    return;
  auto choose = [&](auto &&choose, int start, int left, int cost) -> void {
    if (!R[best]) {
      cover(left, cost);
      return;
    }
    for (int j = start; j < 6; j++) {
      int i = pc[best][j];
      if (!allowed[i] || !R[F[i][0]] || !R[F[i][1]] || !R[F[i][2]])
        continue;
      int delta = Q[i] >= 2 ? 3 * (Q[i] - 1) : 0;
      if (delta > cost)
        continue;
      for (int a : F[i])
        R[a]--;
      Q[i]++;
      allowed[i]--;
      choose(choose, j, left - 1, cost - delta);
      Q[i]--;
      allowed[i]++;
      for (int a : F[i])
        R[a]++;
    }
  };
  choose(choose, 0, left, cost);
}
// Both complementary arguments constrain the same third difference.
void trial(int cost) {
  nodes[2]++;
  int left = 12 + u;
  for (int j = 0; j < 28; j++)
    R[j] = 2 * M[j] - v[j];
  for (int i = 0; i < 56; i++) {
    int d = mc[T[i]] - 2;
    int cr = 0;
    for (int p : F[i])
      cr -= v[p];
    for (int y = T[i]; y; y &= y - 1)
      cr += ht[__builtin_ctz(y)];
    int l = max(d - 1, d + cr - 1), h = min(d + 1, d + cr + 1);
    if (i == neg) {
      if (l > -1 || h < -1)
        return;
      l = h = -1;
    } else
      l = max(l, 0);
    if (l > h)
      return;
    Q[i] = l;
    allowed[i] = h - l;
    left -= l;
    for (int p : F[i])
      R[p] -= l;
  }
  if (left < 0 || *min_element(R, R + 28) < 0)
    return;
  cover(left, cost);
}
// Enumerate signed level-three coefficients of the marked link.
void edges(int n, int count, int cost, int need) {
  if (!n) {
    if (!need) {
      surplus = cost;
      trial(cost);
    }
    return;
  }
  int p = ord[n - 1], i = X[p], j = Y[p];
  int lb = max({-2, -count, rp[i] - 2 * (remp[i] - 1) - 1,
                rp[j] - 2 * (remp[j] - 1) - 1});
  int ub = min(
      {3, count, 2 * M[p] + (neg >= 0 && ((T[neg] >> i) & (T[neg] >> j) & 1))});
  if (remp[i] == 1)
    ub = min(ub, rp[i]), lb = max(lb, rp[i]);
  if (remp[j] == 1)
    ub = min(ub, rp[j]), lb = max(lb, rp[j]);
  remp[i]--;
  remp[j]--;
  for (int a = lb; a <= ub; a++) {
    int budget = cost - 2 * a * (a - 1);
    if (budget < 0 || abs(need - a) > count - abs(a))
      continue;
    rp[i] -= a;
    rp[j] -= a;
    v[p] = a;
    int tot = 0;
    for (int s : rp)
      tot += abs(s);
    if (tot <= 2 * (count - abs(a)))
      edges(n - 1, count - abs(a), budget, need - a);
    rp[i] += a;
    rp[j] += a;
  }
  remp[i]++;
  remp[j]++;
}
int top[5];
// Each row has sum twice the opposite neighbor defect minus twice the opposite
// pair defect.
void rows(int i, int h, int z, int cost) {
  if (cost < 0 || z > 3 || abs(h) > 8 - i)
    return;
  if (i < 8) {
    for (int t = -1; t <= 1; t++) {
      int p = 4 - deg[i] - t;
      ht[i] = t;
      rp[i] = 2 * t;
      remp[i] = 7;
      rows(i + 1, h - t, z + (t > 0), cost - 3 * p * (p + 1));
    }
    return;
  }
  int b = top[z] - (limit - cost);
  if (b < 0)
    return;
  int len = 2 * (b / 4) - u;
  if (len < 0 || 2 * z + u > len)
    return;
  nodes[1]++;
  edges(28, len, b, -u);
}
void solve() {
  u = -18;
  k = 0;
  memset(deg, 0, sizeof deg);
  int forced = 0, which = -1;
  for (int i = 0; i < 28; i++) {
    M[i] = orig[i] - 48;
    k += M[i] == 2;
    u += M[i];
    deg[X[i]] += M[i];
    deg[Y[i]] += M[i];
  }
  for (int s = 0; s < 256; s++) {
    mc[s] = 0;
    for (int i = 0; i < 28; i++)
      if ((s >> X[i]) & (s >> Y[i]) & 1)
        mc[s] += M[i];
  }
  for (int i = 0; i < 56; i++)
    if (!mc[T[i]])
      forced++, which = i;
  if (forced >= 2)
    return;
  nodes[0]++;
  for (int j = 0; j < 28; j++)
    ord[27 - j] = j;
  for (neg = -1; neg < 56; neg++) {
    if (forced && neg != which)
      continue;
    if (neg >= 0 && mc[T[neg]] > 2)
      continue;
    limit = -1;
    for (int z = 0; z < 4; z++) {
      top[z] = -1;
      for (int a = k; a <= 3; a++)
        for (int Z = z; Z + a <= 3; Z++) {
          if (u + Z < 0)
            continue;
          int C = 9 - 2 * a - (a + Z) * (a + Z - 1) / 2;
          if (C < 0)
            continue;
          top[z] = max(top[z], 12 * C / (9 - 2 * a - Z));
        }
      limit = max(limit, top[z]);
    }
    rows(0, -u, 0, limit - 6 * u * (u + 1) - (neg >= 0 ? 9 : 0));
  }
}
int main() {
  int n = 0, t = 0;
  for (int i = 0; i < 8; i++)
    for (int j = i + 1; j < 8; j++) {
      P[i][j] = n;
      X[n] = i;
      Y[n++] = j;
    }
  for (int i = 0; i < 8; i++)
    for (int j = i + 1; j < 8; j++)
      for (int k = j + 1; k < 8; k++) {
        int s = (1 << i) + (1 << j) + (1 << k);
        T[t] = s;
        idx[s] = t;
        F[t][0] = P[i][j];
        F[t][1] = P[i][k];
        F[t][2] = P[j][k];
        for (int p : F[t])
          pc[p].push_back(t);
        t++;
      }
  while (cin >> orig)
    solve();
  for (ll x : nodes)
    cerr << x << ' ';
  cerr << "\n";
}
