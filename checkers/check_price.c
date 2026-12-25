/* Second checker of the certificates for c(n, d), written without the code of run_price.py. Integers only.

   cc -O2 -o check_price check_price.c && check_price < certificate.json

   Prints  n d price leaves  and returns 0, or prints the reason and returns 1.
   Weights: (*) is tested for every labeling and for all 2^n sets H, not for a least set.
   Tree: read as a stream, so the size of the file does not matter. Accepts only the exact layout written by the search. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;
static int n, d, pairs, pair_no[9][9], depth;
static ll P, Q, leaves, W[36], W1;
static unsigned long long path[1000];

static void bad(const char *why) { printf("rejected: %s\n", why); exit(1); }
static int peek(void) { int c = getchar(); ungetc(c, stdin); return c; }
static void want(const char *s) { for (; *s; s++) if (getchar() != *s) bad("layout"); }

static ll number(void) {
    int c = getchar();
    if (c < '0' || c > '9') bad("number");
    ll v = c - '0';
    if (!v && peek() >= '0' && peek() <= '9') bad("leading zero");
    while (peek() >= '0' && peek() <= '9') {
        v = 10 * v + getchar() - '0';
        if (v > 1000000000000000) bad("number too large");
    }
    return v;
}

static ll gcd(ll a, ll b) { return b ? gcd(b, a % b) : a; }

static void fraction(ll *p, ll *q) { /* in lowest terms, positive */
    want("\"");
    *p = number(), *q = 1;
    if (peek() == '/') { getchar(); *q = number(); if (*q < 2) bad("denominator"); }
    want("\"");
    if (*p < 1 || gcd(*p, *q) != 1) bad("fraction");
}

static void weights(void) {
    ll num[36] = {0}, den[36];
    want("{");
    for (int last = -1;;) {
        want("\"");
        int a = getchar() - '0', b = getchar() - '0';
        want("\":");
        if (a < 0 || b >= n || a >= b) bad("pair");
        if (pair_no[a][b] <= last) bad("pair repeated or out of order");
        last = pair_no[a][b];
        fraction(&num[last], &den[last]);
        if (peek() != ',') break;
        getchar();
    }
    want("}");
    W1 = 1;
    for (int e = 0; e < pairs; e++) if (num[e]) W1 = W1 / gcd(W1, den[e]) * den[e];
    if (W1 > 1000000) bad("denominators");
    ll total = 0;
    for (int e = 0; e < pairs; e++) total += W[e] = num[e] ? num[e] * (W1 / den[e]) : 0;
    if ((__int128)total * Q != (__int128)P * W1) bad("the weights do not add up to the price");
    ll all = 1;
    for (int i = 0; i < n; i++) all *= d;
    for (ll code = 0; code < all; code++) { /* one labeling per partition */
        int x[9], used = 0;
        ll c = code;
        for (int i = 0; i < n && used >= 0; i++) x[i] = c % d, c /= d, used = x[i] > used ? -1 : used + (x[i] == used);
        if (used < 2) continue; /* constant, or the names of the labels are not in order of appearance */
        for (int H = 0; H < 1 << n; H++) {
            ll lost = 0, seen[9] = {0};
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                ll w = W[pair_no[i][j]];
                int touched = (H >> i | H >> j) & 1;
                if (x[i] == x[j] && touched) lost += w;
                if (x[i] != x[j] || touched) seen[i] += w, seen[j] += w;
            }
            int ok = lost >= W1;
            for (int i = 0; i < n; i++) ok |= !(H >> i & 1) && seen[i] >= W1;
            if (!ok) bad("the weights are not sufficient");
        }
    }
}

static int before(unsigned long long a, unsigned long long b) { /* compare the lists of elements */
    for (int e = 0; e < pairs; e++) if ((a >> e & 1) != (b >> e & 1)) return a >> e & 1;
    return 0;
}

static void node(void) {
    if (peek() == '{') {
        want("{\"q\":");
        ll q = number(), total = 0, load[36] = {0};
        if (q < 1) bad("denominator of a leaf");
        want(",\"y\":[");
        for (;;) {
            want("[");
            ll i = number();
            want(",");
            ll y = number();
            want("]");
            if (i >= depth || y < 1) bad("multiplier");
            total += y;
            for (int e = 0; e < pairs; e++) if (path[i] >> e & 1) load[e] += y;
            if (peek() != ',') break;
            getchar();
        }
        want("]}");
        for (int e = 0; e < pairs; e++) if (load[e] > q) bad("a pair is used more than once");
        if ((__int128)total * Q < (__int128)P * q) bad("a leaf below the price");
        leaves++;
        return;
    }
    int x[9], used = 0, H = 0;
    want("[\"");
    for (int i = 0; i < n; i++) {
        x[i] = getchar() - '0';
        if (x[i] < 0 || x[i] > used || x[i] >= d) bad("labeling");
        used += x[i] == used;
    }
    if (used < 2) bad("constant labeling");
    want("\",\"");
    for (int last = -1; peek() != '"';) {
        int i = getchar() - '0';
        if (i <= last || i >= n) bad("set H");
        last = i, H |= 1 << i;
    }
    want("\",[");
    unsigned long long s[10] = {0}, list[10];
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        unsigned long long e = 1ull << pair_no[i][j];
        int touched = (H >> i | H >> j) & 1;
        if (x[i] == x[j] && touched) s[n] |= e;
        if (x[i] != x[j] || touched) s[i] |= e, s[j] |= e;
    }
    for (int i = 0; i < n; i++) if (H >> i & 1) s[i] = 0;
    int k = 0;
    for (int i = 0; i <= n; i++) { /* drop a set contained in another one: its inequality implies the other */
        int keep = s[i] != 0;
        for (int j = 0; j <= n; j++) if (j != i && (s[i] | s[j]) == s[j] && (s[i] != s[j] || j < i)) keep = 0;
        if (!keep) continue;
        int at = k++;
        for (; at && before(s[i], list[at - 1]); at--) list[at] = list[at - 1];
        list[at] = s[i];
    }
    if (!k || depth >= 999) bad("no alternatives");
    for (int i = 0; i < k; i++) {
        if (i) want(",");
        path[depth++] = list[i];
        node();
        depth--;
    }
    want("]]"); /* also rejects a missing or an extra alternative */
}

static int roots;
static void root(int done, int top) { /* star forests: parts >= 2, not increasing */
    if (done == n) {
        if (roots++) want(",");
        node();
        return;
    }
    for (int a = n - done < top ? n - done : top; a > 1; a--) {
        int was = depth;
        for (int i = 1; i < a; i++) path[depth++] = 1ull << pair_no[done][done + i];
        root(done + a, a);
        depth = was;
    }
}

int main(void) {
    want("{\"n\":");
    n = (int)number();
    want(",\"d\":");
    d = (int)number();
    if (n > 9 || d < 2 || d >= n) bad("parameters");
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pair_no[i][j] = pair_no[j][i] = pairs++;
    want(",\"price\":");
    fraction(&P, &Q);
    want(",\"weights\":");
    weights();
    want(",\"trees\":[");
    root(0, n);
    want("]}");
    if (getchar() != EOF) bad("data after the certificate");
    printf("%d %d %lld/%lld %lld\n", n, d, P, Q, leaves);
    return 0;
}
