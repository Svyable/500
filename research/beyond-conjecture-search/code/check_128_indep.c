/* Independent recheck of the Erdős 128 exhaustive scan.
 * Graph6 decoding walks bits in the opposite inner order from check_128_geng.c
 * only in the sense that adjacency is stored as an edge list and density is
 * counted by scanning pairs, not by masked neighbour popcounts.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int n, half, need;
static unsigned char edge[32][32];

static int decode(const char *line) {
    size_t len = strlen(line);
    while (len && (line[len-1]=='\n' || line[len-1]=='\r')) len--;
    if (len < 1) return 0;
    n = (unsigned char)line[0] - 63;
    if (n < 1 || n > 31) return 0;
    memset(edge, 0, sizeof(edge));
    int byte = 1, shift = 5;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (byte >= (int)len) return 0;
            int val = (unsigned char)line[byte] - 63;
            if ((val >> shift) & 1) {
                edge[i][j] = edge[j][i] = 1;
            }
            if (shift == 0) { shift = 5; byte++; }
            else shift--;
        }
    }
    return 1;
}

static int triangle_free(void) {
    for (int a = 0; a < n; a++)
        for (int b = a+1; b < n; b++) if (edge[a][b])
            for (int c = b+1; c < n; c++)
                if (edge[a][c] && edge[b][c]) return 0;
    return 1;
}

static int half_dense(void) {
    int idx[32];
    for (int i = 0; i < half; i++) idx[i] = i;
    for (;;) {
        int e = 0;
        for (int x = 0; x < half; x++)
            for (int y = x+1; y < half; y++)
                e += edge[idx[x]][idx[y]];
        if (e < need) return 0;
        int p = half - 1;
        while (p >= 0 && idx[p] == n - half + p) p--;
        if (p < 0) return 1;
        idx[p]++;
        for (int q = p+1; q < half; q++) idx[q] = idx[q-1] + 1;
    }
}

int main(void) {
    char line[256];
    unsigned long long seen = 0, cand = 0;
    int fixed = -1;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>') continue;
        if (!decode(line)) { fprintf(stderr, "decode failure\n"); return 2; }
        if (fixed < 0) {
            fixed = n; half = n/2; need = (n*n)/50 + 1;
        } else if (n != fixed) { fprintf(stderr, "mixed order\n"); return 2; }
        seen++;
        if (triangle_free() && half_dense()) {
            cand++;
            printf("CANDIDATE %s", line);
        }
    }
    printf("SUMMARY n=%d seen=%llu candidates=%llu\n", fixed, seen, cand);
    return cand ? 1 : 0;
}
