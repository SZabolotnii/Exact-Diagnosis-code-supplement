/* All multigraphs with a given number of results: is any of them exact for two labels and <= f silent losses?

   cc -O3 -o exhaust exhaust.c && ./exhaust n f total [parts part]

Agents are numbered by non-increasing degree, which loses no graph up to renaming. A pair has at most f + 1 copies
(Lemma 3.3(a)); every agent needs a pair with f + 1 copies (Lemma 3.3(c)). The least loss that silences every witness is a
closure: an agent with more than f zeros must lose all its ones, and each lost one is a new zero at the other end. */
#include <stdio.h>
#include <stdlib.h>

static int n, f, m[12][12], deg[12], xs[2048], nx, parts = 1, part = 0;
static long long tested, exact, nodes;

static int bad(int x) {
  int z[12], h = 0, q[12], k = 0, lost = 0, done = 0;
  for (int i = 0; i < n; i++) {
    z[i] = 0;
    for (int j = 0; j < n; j++) if ((x >> i ^ x >> j) & 1) z[i] += m[i][j];
    if (z[i] > f) h |= 1 << i, q[k++] = i;
  }
  for (int p = 0; p < k; p++) {
    int i = q[p];
    for (int j = 0; j < n; j++) if (j != i && !(done >> j & 1) && !((x >> i ^ x >> j) & 1) && m[i][j]) {
      if ((lost += m[i][j]) > f) return 0;
      if ((z[j] += m[i][j]) > f && !(h >> j & 1)) h |= 1 << j, q[k++] = j;
    }
    done |= 1 << i;
  }
  return 1;
}

static void leaf(void) {
  tested++;
  for (int p = 0; p < nx; p++) if (bad(xs[p])) {
    int x = xs[p];
    for (; p; p--) xs[p] = xs[p - 1];
    xs[0] = x;
    return;
  }
  if (!exact++) {
    printf("exact:");
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (m[i][j]) printf(" %d%d:%d", i, j, m[i][j]);
    puts("");
  }
}

/* pair (i, j); left results still to place; deg[v] counts what is placed so far */
static void go(int i, int j, int left) {
  if (j == n) {
    int top = 0;
    for (int w = 0; w < n; w++) if (m[i][w] > f) top = 1;
    if (!top || (i && deg[i] > deg[i - 1])) return;
    for (int w = i + 1; w < n; w++) if (deg[w] > deg[i]) return;
    if (i == n - 2) {
      top = 0;
      for (int w = 0; w < n; w++) if (m[n - 1][w] > f) top = 1;
      if (!left && top) leaf();
      return;
    }
    /* the rest has 2 * left ends, and no later agent may exceed deg[i] */
    int room = 0;
    for (int w = i + 1; w < n; w++) room += deg[i] - deg[w];
    if (room < 2 * left) return;
    if (i == 0 && nodes++ % parts != part) return;
    i++, j = i + 1;
  }
  for (int k = 0; k <= f + 1 && k <= left; k++) {
    m[i][j] = m[j][i] = k; deg[i] += k; deg[j] += k;
    go(i, j + 1, left - k);
    deg[i] -= k; deg[j] -= k;
  }
  m[i][j] = m[j][i] = 0;
}

int main(int c, char **v) {
  if (c < 4) return 2;
  n = atoi(v[1]); f = atoi(v[2]);
  if (c > 5) parts = atoi(v[4]), part = atoi(v[5]);
  for (int x = 1; x < 1 << (n - 1); x++) xs[nx++] = x;
  go(0, 1, atoi(v[3]));
  printf("n=%d f=%d total=%s part=%d/%d graphs=%lld exact=%lld\n", n, f, v[3], part, parts, tested, exact);
  return 0;
}
