#include "window_rows.h"
#include <immintrin.h>
struct Case {
  U m[3];
  int s[3], p[3], h, b, c;
};
constexpr U C0 = 0xffffff;
struct Set {
  U m;
  int e, w;
};
struct DCache {
  Add d;
  vector<U> t;
  DCache(const char *f) : d(f), t(1u << 24) {}
  int cost(U m) {
    auto &j = t[m & C0];
    if (!j) {
      U x = d.root;
      while (x >= 128 && d.g[x].t < 24) {
        auto [v, a, b] = d.g[x];
        x = m >> v & 1 ? b : a;
      }
      j = x + 1;
    }
    U x = j - 1;
    while (x >= 128) {
      auto [v, a, b] = d.g[x];
      x = m >> v & 1 ? b : a;
    }
    return x ? x - 1 : 99;
  }
};
DCache F("g46"), G("w24");
vector<Set> lists[8192];
int stamps[8192], now;
unordered_map<U, Row *> forced;
int wp(U s, int e) { return pc(s) <= 14 ? min(G.cost(s), 63) : e; }
int q(int t) { return t * (t - 1) / 2; }
long n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0, n5 = 0, n6 = 0, n7 = 0;

void explore(U W, Case &r, int low) {
  vector<Set> chosen[3];
  int s[3], k[3], d[3], p[3], y[3];
  for (int i = 0; i < 3; i++) {
    s[i] = r.s[i];
    k[i] = s[i] - pc(r.m[i]);
    p[i] = r.p[i];
  }
  int core = pc(W & C0);
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, l = (i + 2) % 3;
    d[i] = k[j] + k[l] - core + p[i];
    y[i] = d[i] + pc(r.m[j] & r.m[l]);
    assert(d[i] >= 0 && p[i] >= 0 && k[i] >= 9 && k[i] <= core);
  }
  int u[3], v[3];
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, l = (i + 2) % 3;
    u[i] = q(s[i]) - y[j] * y[l];
    v[i] = u[i] + q(k[i]) - d[j] * d[l];
  }
  vector<Set> *L[3];
  int mn[3], mw[3], N[3];
  // Cache all exact-size core masks in the current complement, one list per
  // tail, size and membership at 83. Prices are truncated only beyond the
  // usable range.
  int order[3] = {0, 1, 2};
  sort(order, order + 3, [&](int i, int j) { return s[i] < s[j]; });
  for (int i : order) {
    int a = (r.h >> i) & 1;
    int key = (r.m[i] >> 24) * 32 + 2 * (k[i] - 8) + a;
    assert(key >= 0 && key < 8192);
    auto &l = lists[key];
    L[i] = &l;
    if (stamps[key] != now) {
      stamps[key] = now;
      l.clear();
      U P = W & C0 & ~4u;
      int sz = k[i] - 1 + a;
      for (U o = (1u << sz) - 1; o < (1u << (core - 1));) {
        U M = _pdep_u32(o, P) | r.m[i] | (a ? 0 : 4);
        U b = o & -o, z = o + b;
        o = z | (((z ^ o) / b) >> 2);
        int e = F.cost(M);
        if (e > 41)
          continue;
        int w = wp(M, e);
        l.push_back({M, e, w});
      }
      sort(l.begin(), l.end(), [](auto &a, auto &b) { return a.e < b.e; });
    }
    if (l.empty())
      return;
    auto &out = chosen[i];
    mn[i] = 99;
    mw[i] = 99;
    int budget = r.b;
    for (int j = 0; j < 3; j++)
      if (j != i)
        budget -= (low >> j & 1) ? 24 : 30;
    if ((low >> i & 1))
      budget = min(29, budget);
    else if (budget < 30)
      return;
    for (auto a : l) {
      if (a.e > budget)
        break;
      if ((low >> i & 1) && !(a.m & 3))
        continue;
      if (!(low >> i & 1)) {
        if (pc(low) == 2 && (a.m & 7))
          continue;
        a.e = max(30, a.e);
      }
      out.push_back(a);
      mw[i] = min(mw[i], a.w);
    }
    if (out.empty())
      return;
    L[i] = &out;
    mn[i] = out.front().e;
    if (mn[i] > u[i] || mw[i] > v[i])
      return;
  }
  if (mn[0] + mn[1] + mn[2] > r.b || mw[0] + mw[1] + mw[2] > r.c)
    return;
  // All pair capacities use the original single-colour slot counts.
  int initial[3] = {u[0], u[1], u[2]};
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, l = (i + 2) % 3;
    u[i] = min({u[i], r.b - mn[j] - mn[l], u[i] + initial[j] - q(y[l]) - mn[j],
                u[i] + initial[l] - q(y[j]) - mn[l]});
    v[i] = min(v[i], r.c - mw[j] - mw[l]);
    N[i] = upper_bound(L[i]->begin(), L[i]->end(), u[i],
                       [](int k, auto &a) { return k < a.e; }) -
           L[i]->begin();
    if (!N[i])
      return;
  }
  n1++;
  sort(order, order + 3, [&](int i, int j) { return N[i] < N[j]; });
  int a = order[0], b = order[1], c = order[2];
  n2 += 1L * N[a] * N[b];
  for (int ia = 0; ia < N[a]; ia++) {
    auto [x, ex, wx] = (*L[a])[ia];
    if (wx > v[a])
      continue;
    Row *rx = s[a] <= 11 ? forced.at(x) : nullptr;
    for (int ib = 0; ib < N[b]; ib++) {
      auto [z, ez, wz] = (*L[b])[ib];
      if (ez + ex + mn[c] > r.b)
        break;
      if (wz > v[b] || wz + wx + mw[c] > r.c || pc(x & z) != y[c])
        continue;
      if ((low >> a & 1) && (low >> b & 1) && ((x | z) & 3) != 3)
        continue;
      if ((low >> a & 1) && !(low >> b & 1) && !(r.h >> c & 1) && !(x & 3 & ~z))
        continue;
      if ((low >> b & 1) && !(low >> a & 1) && !(r.h >> c & 1) && !(z & 3 & ~x))
        continue;
      // The third colour cannot touch a forced neighbour of any shared vertex.
      U f = 0;
      bool ok = true;
      Row *rz = s[b] <= 11 ? forced.at(z) : nullptr;
      for (U h = x & z; h; h &= h - 1) {
        int t = __builtin_ctz(h);
        U tx = rx ? rx->E[t] : 0, tz = rz ? rz->E[t] : 0;
        if (tx & tz) {
          ok = false;
          break;
        }
        f |= tx | tz;
      }
      if (!ok || (f & r.m[c]))
        continue;
      U hx = (x & ~z & C0), hz = (z & ~x & C0);
      if (pc(hx & f) > p[a] || pc(hz & f) > p[b])
        continue;
      n3++;
      // Add the remaining overlaps and all private sites of the last colour.
      auto choose = [&](U h, int n, auto fun) {
        U V = h & ~f;
        int t = pc(V);
        if (n > t)
          return;
        if (!n) {
          fun(0u);
          return;
        }
        for (U i = (1u << n) - 1; i < (1u << t);) {
          U mask = _pdep_u32(i, V);
          U r = i & -i, k = i + r;
          i = k | (((k ^ i) / r) >> 2);
          fun(mask);
        }
      };
      U v0 = (W & ~(x | z) & C0) | r.m[c];
      choose(hx, d[b], [&](U x1) {
        choose(hz, d[a], [&](U z1) {
          U m = v0 | x1 | z1;
          if (bool(m & 4) == bool(r.h >> c & 1))
            return;
          n4++;
          if (pc(low) == 2 && !(low >> c & 1) && (m & 7))
            return;
          int e = F.cost(m);
          if (low >> c & 1) {
            if (e >= 30 || !(m & 3))
              return;
          } else
            e = max(e, 30);
          if (e > u[c] || ex + ez + e > r.b)
            return;
          int w = wp(m, e);
          if (w > v[c] || wx + wz + w > r.c)
            return;
          n5++;
          assert(pc(m) == s[c] && !(m & x & z) && (m | x | z) == W);
          U YY[3];
          YY[a] = x;
          YY[b] = z;
          YY[c] = m;
          for (int i = 0; i < 3; i++)
            if (low >> i & 1) {
              int sh = (i + 1) % 3, oth = (i + 2) % 3;
              if ((YY[sh] & 4) && !(YY[i] & 3 & ~YY[oth]))
                return;
              if ((YY[oth] & 4) && !(YY[i] & 3 & ~YY[sh]))
                return;
              if ((low >> sh & 1) && ((YY[i] | YY[sh]) & 3) != 3)
                return;
            }
          Row *ry = s[c] <= 11 ? forced.at(m) : nullptr;
          if (ry)
            for (U h = m & (x | z); h; h &= h - 1) {
              int t = __builtin_ctz(h);
              U r = ry->E[t];
              if (r & (h & -h & x ? z : x))
                return;
              if ((h & -h & x) && rx && (r & rx->E[t]))
                return;
              if ((h & -h & z) && rz && (r & rz->E[t]))
                return;
            }
          n6++;
          int R[3];
          int b0[3];
          b0[a] = ex;
          b0[b] = ez;
          b0[c] = e;
          int idx = 0;
          for (int t = 0; t < 3; t++) {
            int i = (t + 1) % 3, j = (t + 2) % 3;
            R[t] = min({r.b - b0[i] - b0[j], initial[t],
                        initial[t] + initial[i] - q(y[j]) - b0[i],
                        initial[t] + initial[j] - q(y[i]) - b0[j]});
            if (R[t] < b0[t])
              return;
            if (R[t] < R[idx])
              idx = t;
          }
          swap(YY[0], YY[idx]);
          n7++;
          cout << YY[0] << " " << YY[1] << " " << YY[2] << "\n";
        });
      });
    }
  }
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  auto X = read(10), Y = read(11);
  for (auto &x : X)
    forced[x.v] = &x;
  for (auto &x : Y)
    forced[x.v] = &x;
  string l;
  int C = atoi(argv[1]);
  vector<Case> Q[256];
  ifstream file("U" + to_string(C));
  while (getline(file, l)) {
    stringstream ss(l);
    int A, h, d;
    U m[3];
    ss >> A >> m[0] >> m[1] >> m[2] >> h;
    while (ss >> d) {
      Case r{};
      r.h = h;
      int a[3] = {d / 1000000, d / 10000 % 100, d / 100 % 100};
      // The code carries three core sizes and two private counts.
      int p = d / 10 % 10, q = d % 10;
      r.p[0] = p;
      r.p[1] = q;
      r.p[2] = 2 * C - a[0] - a[1] - a[2] - p - q;
      for (int i = 0; i < 3; i++) {
        r.m[i] = m[i] << 24;
        r.s[i] = a[i] + pc(m[i]);
      }
      auto &[x, y, z] = r.s;
      r.b =
          90 - (x - 10) * (y - 10) - (x - 10) * (z - 10) - (y - 10) * (z - 10);
      int a1 = 0;
      for (auto x : a)
        a1 += x * (x - 1) / 2;
      int t = a[0] + a[1] + a[2] - C;
      r.c = r.b + a1 - t * (t - 1) / 2;
      if (min({x, y, z}) > 11)
        continue;
      Q[A].push_back(r);
    }
  }
  U m;
  int n, w, v;
  long tot = 0, g = 0, all = 0;
  map<int, long> H;
  while (cin >> n >> m >> w >> v)
    if (n == C) {
      assert(pc(m) == 12 && !(m & 4) && pc(~m & C0) == C);
      bool got = false;
      now++;
      for (int j = 0; j < Q[m >> 24].size(); j++) {
        auto &r = Q[m >> 24][j];
        int b[3], z[3], s = 0, k = 0;
        bool ok = true;
        for (int i = 0; i < 3; i++) {
          U W = (~m & 0xffffff) | r.m[i];
          if ((r.h >> i) & 1)
            W &= ~4u;
          if (r.s[i] == 10 && pc(r.m[i]) == 1) {
            if (!(W >> 23 & 1) || r.p[i] < 1 ||
                ((r.m[0] ^ r.m[1] ^ r.m[2]) != (r.m[0] | r.m[1] | r.m[2]) &&
                 (r.m[(i + 1) % 3] & r.m[i] || r.m[(i + 2) % 3] & r.m[i])))
              ok = false;
          }
          for (int d = 0; d < 3; d++)
            if (d != i && r.s[d] == 10 && pc(r.m[d]) == 1)
              W &= ~(1u << 23);
          b[i] = max(F.cost(W), r.s[i] == 10 ? ((W & 4) ? 25 : 36) : 24);
          z[i] = F.cost(W & ~7u);
          s += b[i];
        }
        if (!ok || s > r.b)
          continue;
        bool good = 0;
        for (int i = 0; i < 3; i++) {
          int a = (i + 1) % 3, d = (i + 2) % 3;
          if (b[i] < 30 && b[i] + max(30, b[a]) + max(30, b[d]) <= r.b)
            good = 1;
          if (!(m & 7) && b[i] < 30 && b[a] < 30 &&
              b[i] + b[a] + max(z[d], b[d]) <= r.b)
            good = 1;
        }
        if (!good)
          continue;
        // L lists the graphs whose actual costs are below 30.
        for (int L = 1; L < 7; L++) {
          if (L & r.h)
            continue;
          if (pc(L) == 2 && (m & 7))
            continue;
          int k = 0;
          for (int i = 0; i < 3; i++)
            k += (L >> i & 1) ? b[i] : max(30, pc(L) == 2 ? z[i] : b[i]);
          if (k <= r.b)
            explore(~m, r, L);
        }
        got = true;
        all++;
        H[m >> 24]++;
      }
      if (got)
        g++;
      tot++;
      if (tot % 1000 == 0)
        cerr << tot << " " << g << " " << n1 << " " << n2 << " " << n3 << " "
             << n4 << " " << n5 << " " << n6 << " " << n7 << " "
             << clock() / 1e6 << endl;
    }
  cerr << tot << " " << g << " " << n1 << " " << n2 << " " << n3 << " " << n4
       << " " << n5 << " " << n6 << " " << n7 << " " << clock() / 1e6 << endl;
  cerr << C << " " << tot << " -> " << g << " " << all << endl;
  for (auto [a, b] : H)
    cerr << a << ":" << b << " ";
  cerr << endl;
}
