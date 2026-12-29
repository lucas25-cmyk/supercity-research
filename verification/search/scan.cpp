#include "adds.h"
int pc(U x) { return __builtin_popcount(x); }
int q(int x) { return x * (x - 1) / 2; }
struct Node {
  int i;
  U v[4];
};
struct Quad {
  int cap;
  U r;
  vector<Node> g;
  Quad(string f, int E, bool binary = false) : cap(E) {
    ifstream in(f);
    U a, b;
    int i;
    in >> r >> a >> b;
    g.resize(128, Node{32});
    Node x;
    while (in >> i >> x.v[0] >> x.v[1]) {
      x.i = i - 81;
      if (binary)
        x.v[2] = x.v[3] = x.v[1];
      else
        in >> x.v[2] >> x.v[3];
      g.push_back(x);
    }
    assert(r > 1 && r < g.size());
  }
  U core(U S, U a, U b) const {
    U x = r;
    while (g[x].i < 24) {
      auto &y = g[x];
      U v = 1u << y.i;
      x = y.v[(S & v) ? ((a & v) ? 2 : (b & v) ? 3 : 1) : 0];
    }
    return x;
  }
  int price(U x, U t) const {
    while (x >= 128) {
      auto &y = g[x];
      x = y.v[t >> (y.i - 24) & 1];
    }
    return x ? min(int(x - 1), cap + 1) : cap + 1;
  }
};
const U K = 0xffffff;
U A, W, T;
int u, c;
struct Shape {
  int s[3], p[3], d[3];
};
vector<Shape> types;
void shapes(int C) {
  for (int i = 9; i <= 12; i++)
    for (int j = i; j <= 12; j++)
      for (int k = j; k <= 12; k++)
        for (int a = 0; a <= 3; a++)
          for (int b = 0; b <= 3; b++) {
            int z = 2 * C - i - j - k - a - b;
            if (z < 0 || (i == j && a > b) || (j == k && b > z))
              continue;
            types.push_back({{i, j, k},
                             {a, b, z},
                             {j + k - C + a, i + k - C + b, i + j - C + z}});
          }
}
long long tests, base1, base2, base3, hits, aa;
Quad *cliq, *q90, *q91, *q10;
Quad *lookup(int s, int p) {
  if (s == 9 && p == 0)
    return q90;
  if (s == 9 && p == 1)
    return q91;
  if (s == 10 && p == 0)
    return q10;
  return cliq;
}
void combi(U m, int n, auto fn) {
  if (n == pc(m)) {
    fn(m);
    return;
  }
  if (!n) {
    fn(0);
    return;
  }
  U last = 1 << pc(m);
  for (U x = (1u << n) - 1; x < last;) {
    fn(__builtin_ia32_pdep_si(x, m));
    U a = x & -x, b = x + a;
    x = b | (((x ^ b) >> 2) / a);
  }
}
struct Item {
  U m, a, b, t;
  int e;
};
vector<Item> L;
int limit;
void rec(Quad &f, U x, int i, U a, U b, U p, int d, int e, int r) {
  if (!x || d < 0 || e < 0 || r < 0 || pc(W >> i) < d + e + r)
    return;
  if (i == 24) {
    int m = f.price(x, T);
    if (m <= limit)
      L.push_back({a | b | p, a, b, x, m});
    return;
  }
  auto g = f.g[x];
  U h = 1u << i;
  rec(f, g.i == i ? g.v[0] : x, i + 1, a, b, p, d, e, r);
  if (W & h) {
    if (r)
      rec(f, g.i == i ? g.v[1] : x, i + 1, a, b, p | h, d, e, r - 1);
    if (d)
      rec(f, g.i == i ? g.v[2] : x, i + 1, a | h, b, p, d - 1, e, r);
    if (e)
      rec(f, g.i == i ? g.v[3] : x, i + 1, a, b | h, p, d, e - 1, r);
  }
}
long long tail0, tail1, tail2;
int bc, tt;
void init(int h) { tail0 = tail1 = tail2 = 0; }
struct Mask {
  int m, e, n;
};
struct Costs {
  int minall, n;
  Mask l[256];
};
int floorT[3];
U aC[3];
bool ten = false;
int bound(U B) { return B & 4 && B & 3 ? 24 : 30; }
int dl[3][3];
int privtail(int k, int m) {
  if (k != 9 || pc(m) != 2 || m == 3)
    return 0;
  return (m & 1) ? 1 : m;
}
void tails(Shape &sh, U X, U Y, U Z, U ids[], Quad *f[]) {
  auto &k = sh.s;
  auto &d = sh.d;
  U w[3] = {X, Y, Z};
  Costs C[3];
  int ord[3] = {0, 1, 2};
  int sum = 0;
  for (int j = 0; j < 3; j++) {
    auto &L = C[j];
    L.n = 0;
    L.minall = 99;
    U t = cliq->core(w[j], 0, 0);
    for (U m = T;; m = (m - 1) & T) {
      int s = k[j] + pc(m),
          e = max({f[j]->price(ids[j], m), cliq->price(t, m), bound(w[j])});
      if (s >= 11 && e <= q(s) - d[(j + 1) % 3] * d[(j + 2) % 3] &&
          e <= bc - 48) {
        L.l[L.n++] = {(int)m, e, s};
        L.minall = min(L.minall, e);
      }
      if (!m)
        break;
    }
    sum += L.minall;
    if (!L.n)
      return;
  }
  if (sum > bc)
    return;
  tail0++;
  sort(ord, ord + 3, [&](int i, int j) { return C[i].n < C[j].n; });
  int i = ord[0], j = ord[1], r = ord[2];
  auto &a = C[i], &b = C[j], &l = C[r];
  int price[256] = {};
  for (int z = 0; z < l.n; z++)
    price[l.l[z].m] = l.l[z].e;
  for (int x = 0; x < a.n; x++) {
    auto [m, e, s] = a.l[x];
    if (e + b.minall + l.minall > bc)
      continue;
    int pa = privtail(k[i], m);
    for (int y = 0; y < b.n; y++) {
      auto [n, g, v] = b.l[y];
      if (e + g + l.minall > bc)
        continue;
      int pb = privtail(k[j], n);
      if ((pa & n) || (pb & m))
        continue;
      int h = d[r] + pc(m & n);
      int out = q(s) - h * d[j], out2 = q(v) - h * d[i];
      if (e > out || g > out2 || e + g > out + out2 - q(h))
        continue;
      int need = T & ~(m | n), free = (m ^ n) & ~(pa | pb);
      for (int op = free;; op = (op - 1) & free) {
        int z = need | op, cc = price[z];
        if (cc && e + g + cc <= bc && !(privtail(k[r], z) & (m | n))) {
          int t = pc(z) + k[r];
          int B = q(s) + q(v) + q(t) - q(s + v + t - u);
          int h1 = d[i] + pc(n & z), h2 = d[j] + pc(m & z);
          int q1 = q(s) - h2 * h, q2 = q(v) - h1 * h, q3 = q(t) - h1 * h2;
          if (e + g + cc <= B && e <= q1 && g <= q2 && cc <= q3 &&
              e + g <= q1 + q2 - q(h) && e + cc <= q1 + q3 - q(h2) &&
              g + cc <= q2 + q3 - q(h1)) {
            tail1++;
            U J[3];
            J[i] = w[i] | (U(m) << 24);
            J[j] = w[j] | (U(n) << 24);
            J[r] = w[r] | (U(z) << 24);
            cout << J[0] << " " << J[1] << " " << J[2] << "\n";
          }
        }
        if (!op)
          break;
      }
    }
  }
}
void scan(Shape &s) {
  auto &k = s.s;
  auto &d = s.d;
  auto &p = s.p;
  Quad *f[3];
  for (int i = 0; i < 3; i++)
    f[i] = lookup(k[i], p[i]);
  bc = u == 21 ? 99 : 110;
  limit = f[0]->cap;
  L.clear();
  rec(*f[0], f[0]->r, 0, 0, 0, 0, d[2], d[1], p[0]);
  base1 += L.size();
  for (auto [X, a, b, t, e] : L) {
    combi(W ^ X, p[2], [&](U j) {
      U Y = (W ^ X ^ j) | a;
      combi((W ^ X ^ j), p[1], [&](U i) {
        U Z = (W ^ X ^ i) | b;
        if (k[1] == k[2] && p[1] == p[2] && Y >= Z)
          return;
        tests++;
        U y = f[1]->core(Y, a, Y & Z);
        int g = f[1]->price(y, T);
        if (k[0] == k[1] && p[0] == p[1] && g <= limit && X >= Y)
          return;
        if (e + g + 24 > bc)
          return;
        if (g > f[1]->cap)
          g = max(g, cliq->price(cliq->core(Y, 0, 0), T));
        if (e + g + 24 > bc)
          return;
        base2++;
        U z = f[2]->core(Z, b, Y & Z);
        int h = f[2]->price(z, T);
        if (k[0] == k[2] && p[0] == p[2] && h <= limit && X >= Z)
          return;
        if (e + g + h > bc)
          return;
        if (h > f[2]->cap)
          h = max(h, cliq->price(cliq->core(Z, 0, 0), T));
        if (e + g + h > bc)
          return;
        base3++;
        U ids[] = {t, y, z};
        tails(s, X, Y, Z, ids, f);
      });
    });
  }
}
int main(int argc, char **argv) {
  int sz = atoi(argv[1]), C = atoi(argv[2]), n = atoi(argv[3]);
  shapes(C);
  cliq = new Quad("g54", 54, true);
  q90 = new Quad(argv[4], atoi(argv[5]));
  q91 = argc >= 8 ? new Quad(argv[6], atoi(argv[7])) : cliq;
  q10 = argc >= 10 ? new Quad(argv[8], atoi(argv[9])) : cliq;
  for (int h = 0; h < types.size(); h++) {
    if (argc >= 11 && atoi(argv[10]) != h)
      continue;
    init(h);
    int m = 0;
    double start = clock() / 1e6;
    tests = base1 = base2 = base3 = hits = aa = 0;
    ifstream in("remaining-masks.tsv");
    string l;
    getline(in, l);
    while (in >> u >> c >> A) {
      if (u != sz || C != c)
        continue;
      W = ~A & K;
      T = (~A) >> 24;
      auto old = base3;
      if (argc >= 12 && m++ < atoi(argv[11]))
        continue;
      scan(types[h]);
      aa += (base3 > old);
      if ((argc >= 12 ? m : ++m) >= n)
        break;
    }
    cerr << "shape " << h << " inputs " << m << " " << base1 << " " << tests
         << " " << base2 << " " << base3 << " " << aa << " tails " << tail0
         << " " << tail1 << " " << tail2 << " time " << clock() / 1e6 - start
         << endl;
  }
}
