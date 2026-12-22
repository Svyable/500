#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
int n, adj[20], sub[20];
int x(U a, int d) { return a >> (5 * (d - 1)) & 31; }
U setv(U a, int d, int v) { return a ^ (U(x(a, d) ^ v) << (5 * (d - 1))); }
U mirror(U a) {
  U b = 0;
  for (int d = 1; d < n; d++)
    b = setv(b, d, n - 1 - d - x(a, d));
  return b;
}
void orient(int i, int p) {
  sub[i] = 1 << i;
  for (int s = adj[i] & ~(1 << p); s; s &= s - 1) {
    int j = __builtin_ctz(s);
    orient(j, i);
    sub[i] |= sub[j];
  }
}
pair<U, int> enc(int i, int p) {
  pair<U, int> a[20];
  int k = 0;
  for (int s = adj[i] & ~(1 << p); s; s &= s - 1)
    a[k++] = enc(__builtin_ctz(s), i);
  sort(a, a + k);
  U v = 1;
  int len = 2;
  for (int j = 0; j < k; j++)
    v = (v << a[j].second) + a[j].first, len += a[j].second;
  return {v * 2, len};
}
void build(U a) {
  fill(begin(adj), end(adj), 0);
  for (int d = 1; d < n; d++) {
    int i = x(a, d);
    adj[i] |= 1 << (i + d);
    adj[i + d] |= 1 << i;
  }
  orient(0, 25);
}
uint64_t shape() {
  U v = ~U(0);
  for (int i = 0; i < n; i++) {
    if (2 * __builtin_popcount(sub[i]) < n)
      continue;
    bool ok = 1;
    for (int s = adj[i]; s; s &= s - 1) {
      int j = __builtin_ctz(s);
      if ((sub[j] >> i & 1) == 0 && 2 * __builtin_popcount(sub[j]) > n)
        ok = 0;
    }
    if (ok)
      v = min(v, enc(i, 25).first);
  }
  return v;
}
template <class Emit> void step(U a, Emit emit) {
  build(a);
  int masks[20];
  for (int d = 1; d < n; d++) {
    int i = x(a, d);
    int z = (sub[i] >> (i + d) & 1) ? sub[i + d] : sub[i];
    masks[d] = (z ^ (z >> d)) & ((1 << (n - d)) - 1) & ~(1 << i);
  }
  emit(a);
  for (int d = 1; d < n; d++)
    for (int s = masks[d]; s; s &= s - 1)
      emit(setv(a, d, __builtin_ctz(s)));
}
// Independent check of transitions retained for coverage. At this stage
// the new maximum has already been attached to zero. Its code field is 0.
bool valid(U parent, U a) {
  int changes = 0, root[20];
  iota(root, root + n, 0);
  auto find = [&](int i) {
    while (root[i] != i)
      i = root[i];
    return i;
  };
  for (int d = 1; d < n; d++) {
    int i = x(a, d);
    if (i + d >= n)
      return false;
    changes += i != x(parent, d);
    int u = find(i), v = find(i + d);
    if (u == v)
      return false;
    root[u] = v;
  }
  return changes <= 1;
}
using Table = unordered_map<uint64_t, U>;
// Independent target generation by all possible leaf attachments.
// Five bits per old parent in the insertion order.
Table nextTrees(const Table &old) {
  Table t;
  for (auto [code, a] : old) {
    for (int i = 0; i < n - 1; i++) {
      U z = (a << 5) + i;
      U r = z;
      fill(begin(adj), end(adj), 0);
      for (int j = n - 1; j >= 1; j--) {
        int p = r & 31;
        r >>= 5;
        adj[p] |= 1 << j;
        adj[j] |= 1 << p;
      }
      orient(0, 25);
      t.emplace(shape(), z);
    }
  }
  return t;
}
// Work backwards. After complementing if needed, rank n-1 was the new leaf.
// At most one additional edge may touch it, and that edge has to move.
struct Hash {
  size_t operator()(U x) const {
    return uint64_t(x) ^ (uint64_t(x >> 64) * 0xbf58476d1ce4e5b9ULL);
  }
};
unordered_set<U, Hash> dead[21];
uint64_t fuel;
U traceSteps[21];
bool reversePath(U y) {
  if (fuel == 0)
    return false;
  if (dead[n].count(y))
    return false;
  --fuel;
  traceSteps[n] = y;
  if (n <= 2)
    return true;
  for (U a : {y, mirror(y)}) {
    int touch = 0;
    for (int d = 1; d < n - 1; d++)
      if (x(a, d) + d == n - 1)
        touch = touch ? -1 : d;
    if (touch < 0)
      continue;
    n--;
    auto tryParent = [&](U z) { return valid(z, z) && reversePath(z); };
    bool ok = !touch && tryParent(a);
    for (int d = 1; d < n && !ok && fuel; d++) {
      if (touch && d != touch)
        continue;
      for (int j = 0; j < n - d && !ok && fuel; j++)
        if (j != x(a, d))
          ok = tryParent(setv(a, d, j));
    }
    n++;
    if (ok)
      return true;
  }
  if (fuel && dead[n].size() < 500000) {
    dead[n].insert(y);
    dead[n].insert(mirror(y));
  }
  return false;
}
bool audit() {
  int original = n;
  bool pass = true;
  for (n = 2; n <= original; n++) {
    auto a = traceSteps[n - 1], b = traceSteps[n];
    if (!valid(a, b) && !valid(a, mirror(b)))
      pass = false;
  }
  n = original;
  return pass;
}

int ranks[21], deg[21], edge1[21], edge2[21];
long long nodes;
// For siblings with identical descendant trees, visit the first untouched
// branch before the next. Only used to prune the heuristic witness search.
vector<int> earlier[20];

void siblings(int v, int up) {
  unordered_map<uint64_t, int> last;
  for (int s = adj[v] & ~(1 << up); s; s &= s - 1) {
    int j = __builtin_ctz(s);
    auto signature = uint64_t(enc(j, v).first);
    if (last.count(signature)) {
      for (int z = sub[j]; z; z &= z - 1)
        earlier[__builtin_ctz(z)].push_back(last[signature]);
    }
    last[signature] = sub[j];
    siblings(j, v);
  }
}
bool label(int d, U state, int used, int freeLabels) {
  if (!nodes || !fuel)
    return false;
  nodes--;
  if (d == 0)
    return reversePath(state);
  int possible = freeLabels;
  for (int i = 0; i < n; i++)
    if (ranks[i] >= 0 && deg[i] > 0)
      possible |= 1 << ranks[i];
  if (!(possible & (possible >> d)))
    return false;
  for (int i = 0; i < n - 1; i++)
    if (!(used >> i & 1)) {
      int a = ranks[edge1[i]], b = ranks[edge2[i]];
      if (a >= 0 && b >= 0 && abs(a - b) > d)
        return false;
    }
  // Already fixed endpoints force a length. Reserve enough nearby
  // labels for all still-unlabeled neighbors of each fixed vertex.
  int forced = 0;
  for (int i = 0; i < n; i++)
    if (ranks[i] >= 0 && deg[i]) {
      int a = ranks[i], need = deg[i];
      for (int s = adj[i]; s; s &= s - 1) {
        int j = __builtin_ctz(s);
        if (ranks[j] >= 0 && ranks[j] > a) {
          int b = ranks[j] - a;
          if (b <= d && (forced >> b & 1))
            return false;
          if (b <= d)
            forced |= 1 << b;
        }
        if (ranks[j] >= 0 && abs(a - ranks[j]) <= d)
          need--;
      }
      if (need >
          __builtin_popcount(freeLabels & (((1 << min(n, a + d + 1)) - 1) ^
                                           ((1 << max(0, a - d)) - 1))))
        return false;
    }
  int touched = 0, blocked = 0;
  for (int i = 0; i < n; i++)
    if (ranks[i] >= 0)
      touched |= 1 << i;
  for (int i = 0; i < n; i++)
    if (ranks[i] < 0)
      for (int mask : earlier[i])
        if (!(mask & touched))
          blocked |= 1 << i;
  for (int priority = 2; priority >= 0; priority--) {
    for (int i = 0; i < n - 1; i++)
      if (!(used >> i & 1)) {
        int u = edge1[i], v = edge2[i];
        if ((forced >> d & 1) && priority < 2)
          continue;
        if ((blocked >> u & 1) || (blocked >> v & 1))
          continue;
        if ((ranks[u] >= 0) + (ranks[v] >= 0) != priority)
          continue;
        if (d == n - 1 && deg[u] > 2 && deg[v] > 2)
          continue;
        for (int order = 0; order < 2; order++) {
          swap(u, v);
          int a = ranks[u], b = ranks[v];
          for (int j = 0; j < n - d; j++) {
            if (a < 0 ? !(freeLabels >> j & 1) : a != j)
              continue;
            if (b < 0 ? !(freeLabels >> (j + d) & 1) : b != j + d)
              continue;
            ranks[u] = j;
            ranks[v] = j + d;
            deg[u]--;
            deg[v]--;
            bool ok = label(d - 1, setv(state, d, j), used | (1 << i),
                            freeLabels & ~(1 << j) & ~(1 << (j + d)));
            deg[u]++;
            deg[v]++;
            ranks[u] = a;
            ranks[v] = b;
            if (ok)
              return true;
            if (!nodes || !fuel)
              return false;
          }
        }
      }
  }
  return false;
}
bool solve(U tree, uint64_t code, bool retry = false) {
  if (retry) {
    // Recover a consistent vertex order directly from the centroid code.
    tree = 0;
    vector<int> stack;
    int k = 0;
    for (int j = 2 * n - 1; j >= 0; j--) {
      if (code >> j & 1) {
        if (k)
          tree = (tree << 5) + stack.back();
        stack.push_back(k++);
      } else
        stack.pop_back();
    }
  }
  for (int j = n - 1; j >= 1; j--) {
    int p = tree & 31;
    tree >>= 5;
    edge1[j - 1] = p;
    edge2[j - 1] = j;
  }
  fill(begin(adj), end(adj), 0);
  for (int i = 0; i < n; i++)
    earlier[i].clear();
  for (int i = 0; i < n - 1; i++) {
    adj[edge1[i]] |= 1 << edge2[i];
    adj[edge2[i]] |= 1 << edge1[i];
  }
  int root = 0;
  for (int i = 0; i < n; i++)
    if (__builtin_popcount(adj[i]) > __builtin_popcount(adj[root]))
      root = i;
  orient(root, 25);
  siblings(root, 25);
  for (int trial = 0; trial < (retry ? 400 : 8); trial++) {
    mt19937 rng((retry ? 721931 : 0) + code + trial);
    fill(ranks, ranks + n, -1);
    fill(deg, deg + n, 0);
    for (int i = 0; i < n - 1; i++) {
      int j = rng() % (i + 1);
      swap(edge1[i], edge1[j]);
      swap(edge2[i], edge2[j]);
      if (rng() & 1)
        swap(edge1[i], edge2[i]);
    }
    for (int i = 0; i < n - 1; i++) {
      deg[edge1[i]]++;
      deg[edge2[i]]++;
    }
    nodes = retry ? 20000 * (1 << (trial % 5)) : 10000 * (1 << trial);
    fuel = retry ? 10000 * (1 << (trial % 5)) : 2000 * (1 << trial);
    if (label(n - 1, 0, 0, (1 << n) - 1)) {
      if (!audit())
        abort();
      build(traceSteps[n]);
      if (shape() != code)
        abort();
      return true;
    }
  }
  return false;
}
int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 18;
  if (N < 2 || N > 20)
    return 2;
  Table t = {{2, 0}}, miss[21];
  for (n = 2; n <= N; n++) {
    t = nextTrees(t);
    miss[n] = t;
  }
  for (int trial = 1; trial <= 2; trial++) {
    mt19937 rng(trial);
    vector<U> g = {0};
    for (n = 2; n <= N; n++) {
      vector<U> f;
      unordered_set<uint64_t> seen;
      for (auto a : g)
        step(a, [&](U y) {
          build(y);
          auto code = shape();
          if (!seen.insert(code).second)
            return;
          if (!valid(a, y))
            abort();
          miss[n].erase(code);
          f.push_back(y);
          if (mirror(y) != y)
            f.push_back(mirror(y));
        });
      g.swap(f);
      for (size_t j = g.size(); j > 1; --j)
        swap(g[j - 1], g[rng() % j]);
      cout << trial << " " << n << " " << seen.size() << " still missing "
           << miss[n].size() << endl;
    }
    bool done = true;
    for (int i = 2; i <= N; i++)
      done &= miss[i].empty();
    if (done) {
      cout << "Covered through " << N << endl;
      return 0;
    }
  }
  int errors = 0;
  for (n = 2; n <= N; n++) {
    int rejected = 0;
    for (auto [code, tree] : miss[n])
      if (!solve(tree, code) && !solve(tree, code, true)) {
        cout << "residual " << n << " " << code << endl;
        rejected++;
      }
    cout << "reverse " << n << " " << miss[n].size() - rejected << "/"
         << miss[n].size() << endl;
    errors += rejected;
  }
  cout << "unresolved " << errors << endl;
  return errors != 0;
}
