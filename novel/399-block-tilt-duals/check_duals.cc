#include <array>
#include <cstdio>
#include <cstdlib>

int matches(int x, int y, int k) {
  int m = 0;
  for (int i = 0; i < k; ++i, x /= 3, y /= 3) m += (x % 3 == y % 3);
  return m;
}

int main() {
  const int w2[] = {2, -1, 0};
  const int w3[] = {14, 11, -22, -8};
  int best2 = 0;
  for (int mask = 0; mask < 512; ++mask) {
    int score = 0;
    for (int y = 0; y < 9; ++y) {
      int s = 0;
      for (int x = 0; x < 9; ++x)
        s += ((mask >> x & 1) ? -1 : 1) * w2[matches(x, y, 2)];
      score += std::abs(s);
    }
    if (score > best2) best2 = score;
  }
  if (best2 != 36) return 1;

  // Split 27 input coordinates into three chunks of nine signs.
  // Normalize the first sign to +1: global sign reversal preserves the score.
  static int part[3][512][32] = {};
  for (int g = 0; g < 3; ++g)
    for (int mask = 0; mask < 512; ++mask)
      for (int y = 0; y < 27; ++y)
        for (int j = 0; j < 9; ++j)
          part[g][mask][y] += ((mask >> j & 1) ? -1 : 1) *
            w3[matches(9*g+j, y, 3)];
  int best3 = 0;
  unsigned long long count = 0;
  for (int i = 0; i < 512; i += 2)
    for (int j = 0; j < 512; ++j)
      for (int k = 0; k < 512; ++k) {
        int score = 0;
        for (int y = 0; y < 32; ++y)
          score += std::abs(part[0][i][y] + part[1][j][y] + part[2][k][y]);
        if (score > best3) best3 = score;
        ++count;
      }
  if (count != 67108864 || best3 != 2808) return 2;

  int obstruction = 0;
  for (int y = 0; y < 81; ++y) {
    int s = 0;
    for (int x = 0; x < 81; ++x)
      s += ((x % 3 == x / 9 % 3) ? 1 : -1) *
        w2[matches(x % 9, y % 9, 2)] * w2[matches(x / 9, y / 9, 2)];
    obstruction += std::abs(s);
  }
  if (obstruction != 1944 || obstruction <= 36*36) return 3;
  std::printf("k=2: 512 sign vectors, maximum %d\n", best2);
  std::printf("k=3: %llu normalized sign vectors, maximum %d\n", count, best3);
  std::printf("k=4 tensor counterexample: %d > %d\n", obstruction, 36*36);
}
