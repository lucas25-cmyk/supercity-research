// Expand the core sizes of all 20/14 profiles. Sort colours by anchor cost.
#include "window_rows.h"
#include <immintrin.h>

const U core = 0xffffff;
struct Rule {
  U x, y, z;
  int h, p;
  bool operator<(const Rule &r) const {
    return tie(x, y, z, h, p) < tie(r.x, r.y, r.z, r.h, r.p);
  }
};
map<U, set<Rule>> rules;
vector<Row *> X[256];
vector<unsigned char> mask(1u << 24); // A

struct Cache {
  Add f;
  vector<U> end;
  Cache(const char *file) : f(file), end(1u << 24) {}
  int price(U v) {
    U &j = end[v & core];
    if (!j) {
      U a = f.root;
      while (a >= 128 && f.g[a].t < 24) {
        auto [i, l, r] = f.g[a];
        a = (v >> i & 1) ? r : l;
      }
      j = a + 1;
    }
    U a = j - 1;
    while (a >= 128) {
      auto [i, l, r] = f.g[a];
      a = (v >> i & 1) ? r : l;
    }
    return a ? a - 1 : 99;
  }
};
int main() {
  auto q = read(11);
  for (auto &v : q)
    if (pc(v.v & core) == 9)
      X[v.v >> 24].push_back(&v);
  ifstream rf("U14");
  string line;
  while (getline(rf, line)) {
    stringstream ss(line);
    U a;
    int h, v;
    array<U, 3> t;
    ss >> a >> t[0] >> t[1] >> t[2] >> h;
    while (ss >> v) {
      assert(v == 9090910 || v == 9090901 || v == 9090900);
      int p = v % 100 == 10 ? 0 : v % 100 == 1 ? 1 : 2;
      array<int, 3> o = {0, 1, 2};
      sort(o.begin(), o.end(), [&](int i, int j) {
        return pair(X[t[i]].size() ? X[t[i]].size() : 1ul << 32, t[i]) <
               pair(X[t[j]].size() ? X[t[j]].size() : 1ul << 32, t[j]);
      });
      int r = 0, s = 0;
      for (int i = 0; i < 3; i++) {
        if (o[i] == p)
          s = i;
        r |= ((h >> o[i]) & 1) << i;
      }
      rules[a].insert({t[o[0]], t[o[1]], t[o[2]], r, s});
    }
  }
  Diagram D("z14");
  Cache g("g46"), w("w24");
  for (auto &[A, v] : rules) {

    fill(mask.begin(), mask.end(), 0);
    int size = 0;
    for (U m = (1u << 10) - 1; m <= core;) {
      if (!(m & 4) && D.check(m | (A << 24))) {
        mask[m] = 1;
        size++;
      }
      U k = m & -m, b = m + k;
      m = b | (((b ^ m) / k) >> 2);
    }
    long n = 0, l = 0, yc = 0, zs = 0, ss = 0, possible = 0, kept = 0;
    for (auto [a, b, c, h, p] : v) {
      assert(pc(a) == 2 && !X[a].empty() && !((a & b) && (a & c)));
      assert(pc(b) <= 5 && pc(c) <= 5);
      int u = pc(b), s = pc(c);
      int cap = 90 - (u - 1) * (s - 1) - (u - 1) - (s - 1);
      int cw = cap + 30;
      int lowY = h & 2 ? 31 : 25, lowZ = h & 4 ? 31 : 25;
      for (auto &r : X[a]) {
        U x = r->v & core;
        if (r->c + lowY + lowZ > cap || bool(x & 4) == bool(h & 1))
          continue;
        int wx = w.price(r->v);
        if (wx + (h & 2 ? 38 : 33) + (h & 4 ? 38 : 33) > cw)
          continue;
        n++;
        vector<pair<U, U>> split;

        // Choose four shared sites, then the singleton or the fifth shared
        // site.
        for (U k = x; k; k &= k - 1) {
          U g = k & -k;
          for (U o = x ^ g; o; o = (o - 1) & (x ^ g)) {
            if (pc(o) != 4)
              continue;
            U y = o | (p == 2 ? g : 0), z = (x ^ g ^ o) | (p == 1 ? g : 0);
            if ((p == 2 && g != (y & -y)) || (p == 1 && g != (z & -z)))
              continue;
            if ((h & 2) && (y & 4) || (h & 4) && (z & 4))
              continue;
            if (!(h & 1) &&
                (!(h & 2) != bool(y & 4) || !(h & 4) != bool(z & 4)))
              continue;
            U sy = y | ((a & b) << 24), sz = z | ((a & c) << 24);
            bool ok = true;
            for (U i = sy; i; i &= i - 1)
              if (r->E[__builtin_ctz(i)] & sz) {
                ok = false;
                break;
              }
            if (ok)
              split.emplace_back(y, z);
          }
        }
        if (!split.size())
          continue;
        l += split.size();
        U f = core ^ x;
        if ((h & 1) && (h & 2) && (h & 4))
          continue;
        // Pick the other five core sites from the 15 outside the first support.
        for (U i = 31; i < (1u << 15);) {
          U V = _pdep_u32(i, f);
          U k = i & -i, H = i + k;
          i = H | (((H ^ i) / k) >> 2);
          if (!mask[f ^ V])
            continue;
          yc++;
          for (auto [y, z] : split)
            for (U m = V; m; m &= m - 1) {
              U j = m & -m;
              U yy = y | (b << 24) | (V ^ (p == 2 ? j : 0)),
                zz = z | (c << 24) | (V ^ (p == 1 ? j : 0));
              if (p == 0 && j != (V & -V))
                break;
              if (bool(yy & 4) == bool(h & 2) || bool(zz & 4) == bool(h & 4))
                continue;
              zs++;
              int a1 = g.price(yy);
              if (a1 + r->c + lowZ > cap)
                continue;
              int a2 = g.price(zz);
              if (a1 + a2 + r->c > cap)
                continue;
              ss++;
              if (wx + w.price(yy) + w.price(zz) > cw)
                continue;
              possible++;
              U S[3] = {r->v, yy, zz};
              bool ok = true;
              for (int t = 0; t < 3; t++) {
                U t1 = S[t] & S[(t + 1) % 3], t2 = S[t] & S[(t + 2) % 3];
                int a = pc(S[t]);
                int Q = a * (a - 1) / 2 - pc(t1) * pc(t2);
                if (g.price(S[t]) > Q ||
                    w.price(S[t]) > Q + 36 - pc(t1 & core) * pc(t2 & core))
                  ok = false;
              }
              if (!ok)
                continue;
              ++kept;
              cout << S[0] << " " << S[1] << " " << S[2] << "\n";
            }
        }
      }
    }
    cerr << A << " " << size << " " << v.size() << " " << n << " " << l << " "
         << yc << " " << zs << " " << ss << " " << possible << " " << kept
         << " " << clock() / 1e6 << endl;
  }
}
