// Erdős–Gyárfás, cubic bipartite case. Algorithmic provenance and
// coverage proof in README.md. DELETE_16 is the positive control.
#ifdef DELETE_16
constexpr bool keep16 = false;
#else
constexpr bool keep16 = true;
#endif
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using M = uint64_t;
M bit(int i) { return M(1) << i; }
int pop(M &m) {
  int i = __builtin_ctzll(m);
  m &= m - 1;
  return i;
}
struct Scan {
  int cap, d[64]{}, depth = 0, kind;
  M inc[64]{}, block[64]{}, freePts = ~M(0);
  long long nodes = 0, leaves = 0;
  int mx = 0;
  void add(int p, int q, int r) {
    M t = block[depth] = bit(p) | bit(q) | bit(r);
    while (t) {
      int x = pop(t);
      inc[x] |= bit(depth);
      if (++d[x] == 3)
        freePts ^= bit(x);
    }
    ++depth;
  }
  void undo() {
    M t = block[--depth];
    while (t) {
      int x = pop(t);
      if (d[x]-- == 3)
        freePts ^= bit(x);
      inc[x] ^= bit(depth);
    }
  }
  // endpoints of old simple alternating paths using 1,3,7 blocks (also 2 in the
  // no-C6 branch).
  template <int k> M reach(int p, M ps, M bs) const {
    M res = 0, lines = inc[p] & ~bs;
    while (lines) {
      int j = pop(lines);
      M next = block[j] & ~ps;
      if (k == 1 || k == 3 || (keep16 && k == 7) || (k == 2 && kind == 0))
        res |= next;
      if constexpr (k < (keep16 ? 7 : 3))
        while (next) {
          int x = pop(next);
          if (d[x] > 1)
            res |= reach<k + 1>(x, ps | bit(x), bs | bit(j));
        }
    }
    return res;
  }
  // Split at one level only. All mutable path state belongs to the copy.
  static inline long long extra, found;
  static inline int deepest;
  void dfs(int m, int p, int low) {
    ++nodes;
    mx = std::max(mx, depth);
    // Finish p before pivoting. Prefer a point missing only one block.
    if (d[p] == 3) {
      M active = freePts & (bit(m) - 1);
      if (!active)
        p = m;
      else {
        p = __builtin_ctzll(active);
        while (active) {
          int z = pop(active);
          if (d[z] == 2) {
            p = z;
            break;
          }
        }
      }
      low = 0;
    }
    if (p == m) {
      ++leaves;
      if (leaves == 1) {
        printf("witness %d:", m);
        for (int j = 0; j < depth; ++j)
          printf(" %llx", (unsigned long long)block[j]);
        puts("");
      }
      return;
    }
    // Two fresh labels are possible only as a pair. The next pair
    // through this pivot has strictly larger minimum (linearity).
    M avail = freePts & (bit(std::min(cap, m + 2)) - 1) & ~(bit(low) - 1) &
              ~bit(p) & ~reach<1>(p, bit(p), 0);
    while (avail) {
      int q = pop(avail);
      if (q > m)
        break;
      M cand = avail & (bit(std::min(cap, m + 1 + int(q == m))) - 1);
      if (cand && q < m)
        cand &= ~reach<1>(q, bit(q), 0);
      while (cand) {
        int r = pop(cand);
        add(p, q, r);
        int next = std::max(m, r + 1);
        if (depth == 19 && keep16) {
          Scan child = *this;
          child.nodes = child.leaves = child.mx = 0;
#pragma omp task firstprivate(child, next, p, q)
          {
            child.dfs(next, p, q + 1);
#pragma omp critical
            {
              extra += child.nodes;
              found += child.leaves;
              deepest = std::max(deepest, child.mx);
            }
          }
        } else
          dfs(next, p, q + 1);
        undo();
      }
    }
  }
  void run(int v, int mode) {
    // 0 = no hexagon. Otherwise split by the last line through 0.
    cap = v;
    kind = mode;
    extra = found = deepest = 0;
    int start = 7;
    if (!kind) {
      add(0, 1, 2);
      add(0, 3, 4);
      add(0, 5, 6);
    } else {
      add(0, 1, 3);
      add(1, 2, 4);
      add(0, 2, 5);
      if (kind == 1) {
        add(0, 4, 6);
      } else {
        add(0, 6, 7);
        start = 8;
      }
    }
#pragma omp parallel
#pragma omp single
    dfs(start, 0, 0);
    nodes += extra;
    leaves += found;
    mx = std::max(mx, deepest);
    printf("cap=%d case=%d nodes=%lld depth=%d solutions=%lld\n", v, kind,
           nodes, mx, leaves);
    fflush(stdout);
  }
};

int main() {
  constexpr int cap = keep16 ? 50 : 19;
  long long total = 0;
  for (int k = 0; k < 3; ++k) {
    Scan a;
    a.run(cap, k);
    total += a.leaves;
  }
  return keep16 ? (total != 0) : (total == 0);
}
