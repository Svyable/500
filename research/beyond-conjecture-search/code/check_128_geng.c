/* Exhaustive checker for Erdős 128 counterexamples among triangle-free graphs.
 *
 * Reads graph6 from stdin, as produced by nauty-geng -t.
 * A graph is a counterexample candidate when it is triangle-free and every
 * vertex subset of size floor(n/2) induces at least floor(n^2/50)+1 edges.
 * Induced edge counts are monotone, so larger sets need not be rechecked.
 *
 * Exit status 0 means the scan finished. A candidate is printed and the
 * process still exits 0 after recording it; the caller inspects the receipt.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int n;
static int half;
static int need;
static uint32_t adj[32];

static int popcount32(uint32_t x) {
    return __builtin_popcount(x);
}

static int decode_graph6(const char *line) {
    size_t len = strlen(line);
    while (len && (line[len - 1] == '\n' || line[len - 1] == '\r')) len--;
    if (len < 1) return 0;
    n = (unsigned char)line[0] - 63;
    if (n < 1 || n > 31) return 0;
    memset(adj, 0, sizeof(adj));
    int bit = 0;
    int byte = 1;
    int shift = 5;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (byte >= (int)len) return 0;
            int val = (unsigned char)line[byte] - 63;
            int b = (val >> shift) & 1;
            if (b) {
                adj[i] |= (uint32_t)1 << j;
                adj[j] |= (uint32_t)1 << i;
            }
            if (shift == 0) {
                shift = 5;
                byte++;
            } else {
                shift--;
            }
            bit++;
        }
    }
    (void)bit;
    return 1;
}

static int triangle_free(void) {
    for (int i = 0; i < n; i++) {
        uint32_t ai = adj[i];
        for (int j = i + 1; j < n; j++) {
            if ((ai >> j) & 1u) {
                if (adj[j] & ai) return 0;
            }
        }
    }
    return 1;
}

static int edges_in_mask(uint32_t mask) {
    int e = 0;
    uint32_t m = mask;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        e += popcount32(adj[v] & mask);
    }
    return e / 2;
}

/* Enumerate combinations and abort at the first half-set with too few edges. */
static int every_half_dense(void) {
    int idx[32];
    for (int i = 0; i < half; i++) idx[i] = i;
    for (;;) {
        uint32_t mask = 0;
        for (int i = 0; i < half; i++) mask |= (uint32_t)1 << idx[i];
        if (edges_in_mask(mask) < need) return 0;
        int p = half - 1;
        while (p >= 0 && idx[p] == n - half + p) p--;
        if (p < 0) return 1;
        idx[p]++;
        for (int q = p + 1; q < half; q++) idx[q] = idx[q - 1] + 1;
    }
}

static void print_graph6_line(const char *line) {
    fputs(line, stdout);
    if (line[0] && line[strlen(line) - 1] != '\n') fputc('\n', stdout);
}

int main(void) {
    char line[256];
    unsigned long long seen = 0, candidates = 0, not_tf = 0;
    int header_n = -1;
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == '>' ) continue; /* graph6 header */
        if (!decode_graph6(line)) {
            fprintf(stderr, "decode failure\n");
            return 2;
        }
        if (header_n < 0) {
            header_n = n;
            half = n / 2;
            need = (n * n) / 50 + 1;
            fprintf(stderr, "n=%d half=%d need=%d\n", n, half, need);
        } else if (n != header_n) {
            fprintf(stderr, "mixed order\n");
            return 2;
        }
        seen++;
        if (!triangle_free()) {
            not_tf++;
            continue;
        }
        if (every_half_dense()) {
            candidates++;
            printf("CANDIDATE ");
            print_graph6_line(line);
            fflush(stdout);
        }
        if ((seen % 1000000ull) == 0) {
            fprintf(stderr, "seen %llu candidates %llu\n", seen, candidates);
        }
    }
    fprintf(stderr, "DONE n=%d seen=%llu not_triangle_free=%llu candidates=%llu\n",
            header_n, seen, not_tf, candidates);
    printf("SUMMARY n=%d seen=%llu candidates=%llu\n", header_n, seen, candidates);
    return 0;
}
