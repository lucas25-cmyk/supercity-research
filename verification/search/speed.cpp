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
using KL = array<LL, 3>;
struct HH {
  size_t operator()(const KL &a) const {
    LL v = 0;
    for (LL x : a) {
      v += x;
      v ^= v >> 30;
      v *= 0xbf58476d1ce4e5b9ULL;
      v ^= v >> 27;
      v *= 0x94d049bb133111ebULL;
      v ^= v >> 31;
    }
    return v;
  }
};
unordered_map<KL, vector<U>, HH> tab;
long long writes = 0, mem = 0;
void add(vector<U> &result, Shape &sh, U X, U Y, U Z, U ids[], Quad *f[]) {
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
            result.push_back((J[0] >> 24) | (J[1] >> 24) << 8 |
                             (J[2] >> 24) << 16);
          }
        }
        if (!op)
          break;
      }
    }
  }
}
using Byte = unsigned char;
struct Bounds {
  vector<array<Byte, 4>> m;
  void build(Quad &f) {
    m.resize(f.g.size());
    for (int i = 0; i < f.g.size(); i++) {
      if (f.g[i].i < 24)
        continue;
      m[i].fill(99);
      for (U t = T;; t = (t - 1) & T) {
        int e = f.price(i, t);
        for (int k = 9; k <= 12; k++) {
          int ex = k + pc(t) - 11;
          if (ex >= 0)
            m[i][k - 9] = min<int>(m[i][k - 9], e + (u == 21 ? ex : 0));
        }
        if (!t)
          break;
      }
    }
  }
};
Bounds b0, b1, b2, bcq;
Bounds &get(Quad *q) {
  return q == q90 ? b0 : q == q91 ? b1 : q == q10 ? b2 : bcq;
}
int Lprice(Quad *q, U id, int k) { return get(q).m[id][k - 9]; }
static Byte low[1 << 24], subset[1 << 24];
static U cliqueid[1 << 24];
void prepare() {
  b0.build(*q90);
  b1.build(*q91);
  b2.build(*q10);
  bcq.build(*cliq);
  for (int k = 9; k <= 12; k++)
    combi(K, k, [&](U s) {
      U id = cliq->core(s, 0, 0);
      cliqueid[s] = id;
      low[s] = max(bound(s), Lprice(cliq, id, k));
    });
}
struct Entry {
  U a, b, id, next;
};
static U head[1 << 24];
vector<Entry> vec;
U siz, pri, dim;
int lim;
Quad *pick;
void make(U x, int l, U a, U b, U p, int d, int e, int r) {
  if (!x || d < 0 || e < 0 || r < 0 || 24 - l < d + e + r)
    return;
  if (l == 24) {
    if (Lprice(pick, x, siz) > lim)
      return;
    U w = a | b | p;
    vec.push_back({a, b, x, head[w]});
    head[w] = vec.size() - 1;
    return;
  }
  auto &g = pick->g[x];
  U h = 1u << l;
  make(g.i == l ? g.v[0] : x, l + 1, a, b, p, d, e, r);
  if (r)
    make(g.i == l ? g.v[1] : x, l + 1, a, b, p | h, d, e, r - 1);
  if (d)
    make(g.i == l ? g.v[2] : x, l + 1, a | h, b, p, d - 1, e, r);
  if (e)
    make(g.i == l ? g.v[3] : x, l + 1, a, b | h, p, d, e - 1, r);
}
struct Task {
  Shape s;
  int lim, ymin, zmin, hy, hz, h;
  bool sy, sz, syz;
};
vector<Task> tasks;
void taskgen(int h) {
  Shape sh = types[h];
  int c[3];
  auto k = sh.s, p = sh.p;
  int sm = 0;
  for (int i = 0; i < 3; i++) {
    c[i] = k[i] + p[i] <= 10 ? 1 : 0;
    sm += c[i];
  }
  assert(sm >= 2);
  if (sm == 3) {
    for (auto &x : c)
      x = bc / 3;
  } else {
    assert(k[0] == 9 && !p[0]);
    c[0] = u == 21 ? 40 : 46;
    int j = c[1] ? 1 : 2;
    c[j] = bc - 24 - 1 - c[0];
  }
  for (int i = 0; i < 3; i++)
    if (c[i]) {
      int j = (i + 1) % 3, r = (i + 2) % 3;
      if ((i > j && k[i] == k[j] && p[i] == p[j]) ||
          (i > r && k[i] == k[r] && p[i] == p[r]))
        continue;
      if (sh.d[r] > sh.d[j])
        swap(j, r);
      auto eq = [&](int a, int b) { return k[a] == k[b] && p[a] == p[b]; };
      auto mn = [&](int a) { return a < i && c[a] ? c[a] + 1 : 24; };
      Task t = {
          {{k[i], k[j], k[r]}, {p[i], p[j], p[r]}, {sh.d[i], sh.d[j], sh.d[r]}},
          c[i],
          mn(j),
          mn(r),
          c[j],
          c[r],
          h,
          eq(i, j),
          eq(i, r),
          eq(j, r)};
      tasks.push_back(t);
    }
}
long long potential = 0;
int firstbound[3];
void run(Task &a) {
  auto &s = a.s;
  auto &k = s.s;
  auto &p = s.p;
  Quad *f[] = {pick, lookup(k[1], p[1]), lookup(k[2], p[2])};
  assert(a.lim <= f[0]->cap);
  auto &m0 = get(pick).m;
  auto &m1 = get(f[1]).m;
  auto &m2 = get(f[2]).m;
  combi(W, k[0], [&](U X) {
    U D = W ^ X;
    for (U i = head[X]; i; i = vec[i].next) {
      auto [y, z, t, n] = vec[i];
      int e = m0[t][k[0] - 9];
      if (e > a.lim)
        continue;
      base1++;
      U Y0 = D | y, Z0 = D | z;
      if (subset[Y0] + subset[Z0] + e > bc)
        continue;
      combi(D, p[2], [&](U Pz) {
        U Y = Y0 ^ Pz;
        int g = max<int>(low[Y], a.ymin);
        if (e + g + a.zmin > bc)
          return;
        combi(D ^ Pz, p[1], [&](U Py) {
          U Z = Z0 ^ Py;
          if (a.syz && Y >= Z)
            return;
          tests++;
          int h = max<int>(low[Z], a.zmin);
          if (e + g + h > bc)
            return;
          potential++;
          U t1 = f[1] == cliq ? cliqueid[Y] : f[1]->core(Y, y, Y & Z);
          int v = m1[t1][k[1] - 9];
          if (v < a.ymin && a.ymin > 24)
            return;
          if (a.sy && v <= a.lim && Y < X)
            return;
          if (e + max(g, v) + h > bc)
            return;
          base2++;
          U t2 = f[2] == cliq ? cliqueid[Z] : f[2]->core(Z, z, Y & Z);
          int w = m2[t2][k[2] - 9];
          if (w < a.zmin && a.zmin > 24)
            return;
          if (a.sz && w <= a.lim && Z < X)
            return;
          if (e + max(g, v) + max(h, w) > bc)
            return;
          base3++;
          U ids[] = {t, t1, t2};
          KL akey{
              (LL(t) << 32) | cliqueid[X] | (bound(X) == 30 ? 1u << 31 : 0),
              (LL(t1) << 32) | cliqueid[Y] | (bound(Y) == 30 ? 1u << 31 : 0),
              (LL(t2) << 32) | cliqueid[Z] | (bound(Z) == 30 ? 1u << 31 : 0)};
          if (tab.size() > 2500000 || mem > 80000000)
            tab.clear(), mem = 0;
          auto [it, fresh] = tab.try_emplace(akey);
          vector<U> &out = it->second;
          if (fresh) {
            add(out, s, X, Y, Z, ids, f);
            mem += out.size();
          }
          if (out.empty())
            return;
          bool flip = k[2] + p[2] < k[1] + p[1];
          for (U m : out) {
            U w[] = {X | (m << 24), Y | ((m >> 8) << 24),
                     Z | ((m >> 16) << 24)};
            if (flip)
              swap(w[1], w[2]);
            cout.write((char *)w, 12);
          }
          writes += out.size();
        });
      });
    }
  });
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  u = atoi(argv[1]);
  T = atoi(argv[2]);
  int mx = atoi(argv[3]);
  bc = u == 21 ? 99 : 110;
  cliq = new Quad("g54", 54, true);
  q90 = new Quad("q9-0-46", 46);
  q91 = new Quad("q9-1-36", 36);
  q10 = new Quad("q10-0-38", 38);
  shapes(15);
  prepare();
  memset(subset, 99, sizeof subset);
  for (U i = 0; i <= K; i++)
    if (low[i])
      subset[i] = low[i];
  for (U i = 1; i <= K; i *= 2)
    for (U m = 0; m <= K; m += 2 * i)
      for (U h = m; h < m + i; h++)
        subset[h + i] = min(subset[h + i], subset[h]);
  for (int i = 0; i < types.size(); i++)
    if (argc < 5 || atoi(argv[4]) == i)
      taskgen(i);
  vector<U> All;
  ifstream in("remaining-masks.tsv");
  string line;
  getline(in, line);
  int V, C;
  U B;
  while (in >> V >> C >> B)
    if (V == u && C == 15 && ((~B) >> 24) == T)
      All.push_back(B);
  if (getenv("ITEMS")) {
    ifstream w(getenv("ITEMS"));
    assert(w);
    All.clear();
    while (w >> B) {
      assert((~B >> 24) == T);
      All.push_back(B);
    }
  }
  if (mx < All.size())
    All.resize(mx);
  auto key = [](Task &t) {
    auto s = t.s;
    return tuple(s.s[0], s.p[0], s.d[2]);
  };
  sort(tasks.begin(), tasks.end(),
       [&](Task &a, Task &b) { return key(a) < key(b); });
  cerr << "prepare " << All.size() << " " << tasks.size() << " "
       << clock() / 1e6 << endl;
  for (int i = 0; i < tasks.size();) {
    auto &a = tasks[i];
    auto &s = a.s;
    int j = i;
    lim = a.lim;
    while (j < tasks.size() && key(a) == key(tasks[j]))
      lim = max(lim, tasks[j++].lim);
    siz = s.s[0];
    pri = s.p[0];
    pick = lookup(siz, pri);
    if (lim > pick->cap) {
      cerr << "cap deficit " << siz << " " << pri << " " << lim << endl;
      return 1;
    }
    memset(head, 0, sizeof head);
    vec.clear();
    vec.emplace_back();
    make(pick->r, 0, 0, 0, 0, s.d[2], s.d[1], pri);
    cerr << "lists " << siz << " " << pri << " " << s.d[2] << " " << lim << " "
         << vec.size() - 1 << " " << clock() / 1e6 << endl;
    for (; i < j; i++) {
      tab.clear();
      mem = writes = 0;
      auto &a = tasks[i];
      tests = base1 = base2 = base3 = tail0 = tail1 = potential = 0;
      int act = 0;
      for (auto x : All) {
        A = x;
        W = ~A & K;
        auto b = tail1;
        run(a);
        act += b < tail1;
      }
      cerr << "job " << a.h << " " << a.lim << " " << base1 << " " << tests
           << " " << potential << " " << base2 << " " << base3 << " " << tail0
           << " " << writes << " " << tab.size() << " " << clock() / 1e6
           << endl;
    }
  }
}
