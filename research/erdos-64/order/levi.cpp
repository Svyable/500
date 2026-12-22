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

// Vertices 0..m-1 are points. Block vertices begin at 64.
using U = uint64_t;
struct Verify {
  int cap, mode, n = 0, m = 0, degree[128]{}, nbr[128][3]{};
  bool busy[128]{};
  long long visited = 0, solutions = 0;
  void link(int x, int y) {
    nbr[x][degree[x]++] = y;
    nbr[y][degree[y]++] = x;
  }
  void add(int x, int y, int z) {
    int w = 64 + n++;
    link(x, w);
    link(y, w);
    link(z, w);
  }
  void undo() {
    int w = 64 + --n;
    for (int p : nbr[w])
      --degree[p];
    degree[w] = 0;
  }
  // All simple paths of lengths 2,6,14; additionally length 4 when excluding
  // C6.
  template <int k> void extend(int x, U &mask) {
    busy[x] = true;
    for (int i = 0; i < degree[x]; i++) {
      int y = nbr[x][i];
      if (busy[y])
        continue;
      if (k == 2 || k == 6 || (keep16 && k == 14) || (k == 4 && !mode))
        mask |= U(1) << y;
      if constexpr (k < (keep16 ? 14 : 6))
        if (degree[y] > 1)
          extend<k + 1>(y, mask);
    }
    busy[x] = false;
  }
  U banned(int x) {
    U t = 0;
    extend<1>(x, t);
    return t;
  }
  // At depth 19 copy the entire incidence state. Each worker owns its
  // adjacency arrays and visited marks. The parent counts the prefix once.
  static inline long long extra, found;
  void run(int point = -1, int start = 0) {
    visited++;
    if (point < 0 || degree[point] == 3) {
      point = -1;
      start = 0;
      for (int i = 0; i < m; i++)
        if (degree[i] < 3 && (point < 0 || degree[i] > degree[point]))
          point = i;
    }
    if (point < 0) {
      solutions++;
      return;
    }
    U nope = banned(point) | (U(1) << point);
    // Every unintroduced point is interchangeable. Use the next
    // label for the first such point and its successor for the second.
    int old = m;
    for (int i = start; i <= old && i < cap; i++) {
      if (degree[i] == 3 || ((nope >> i) & 1))
        continue;
      U skip = nope | banned(i);
      for (int j = i + 1; j <= old + (i == old) && j < cap; j++) {
        if (degree[j] == 3 || ((skip >> j) & 1))
          continue;
        m = std::max(old, j + 1);
        add(point, i, j);
        if (n == 19 && keep16) {
          Verify child = *this;
          child.visited = child.solutions = 0;

#pragma omp task firstprivate(child, point, i)
          {
            child.run(point, i + 1);
#pragma omp atomic update
            extra += child.visited;
#pragma omp atomic update
            found += child.solutions;
          }
        } else
          run(point, i + 1);
        undo();
        m = old;
      }
    }
  }
  void test(int v, int k) {
    extra = found = 0;
    cap = v;
    mode = k;
    if (k) {
      m = 6;
      add(0, 1, 3);
      add(1, 2, 4);
      add(0, 2, 5);
    } else {
      m = 3;
      add(0, 1, 2);
    }
#pragma omp parallel
#pragma omp single
    run();
    visited += extra;
    solutions += found;
    printf("check %d %d %lld %lld\n", v, k, visited, solutions);
    fflush(stdout);
  }
};

int main() {
  constexpr int cap = keep16 ? 50 : 19;
  long long total = 0;
  for (int k = 0; k < 2; ++k) {
    Verify a;
    a.test(cap, k);
    total += a.solutions;
  }
  return keep16 ? (total != 0) : (total == 0);
}
