#include "solver.h"
using B = unsigned long long __attribute__((vector_size(64)));
int main(int argc, char **argv) {
  vector<U> all;
  map<U, set<U>> opt;
  map<U, int> cost;
  ifstream in("edges10");
  string t;
  while (getline(in, t)) {
    stringstream ss(t);
    U g, p, c, e;
    ss >> g >> c;
    all.push_back(g);
    cost[g] = c;
    for (U x = g; x; x &= x - 1)
      for (U y = x & (x - 1); y; y &= y - 1)
        opt[g].insert((x & -x) | (y & -y));
    while (ss >> e >> p)
      if (p >= 1000)
        opt[g].erase(e);
  }
  vector<pair<U, U>> Q;
  for (U a : all)
    for (U b : all)
      if (a < b && !(a & b))
        Q.emplace_back(a, b);
  Solver s("raw111", 19);
  auto &G = s.G;
  vector<B> r(G.size());
  int z = 0, q = 0, jj = 0;
  map<int, int> hist;
  for (int i = 0; i < Q.size(); i += 512) {
    int n = min<int>(512, Q.size() - i);
    B grid[32][32] = {};
    for (int j = 0; j < n; j++) {
      auto [a, b] = Q[i + j];
      for (U v : {a, b})
        for (U x : opt[v])
          grid[__builtin_ctz(x)][31 - __builtin_clz(x)][j / 64] |= 1ull
                                                                   << (j % 64);
    }
    for (int j = 2; j < G.size(); j++) {
      auto [t, a, b] = G[j];
      r[j] = t == 1   ? r[a] & r[b]
             : t == 2 ? r[a] | r[b]
                      : grid[__builtin_ctz(a)][__builtin_ctz(b)];
    }
    for (int j = 0; j < n; j++)
      if (r.back()[j / 64] >> (j % 64) & 1) {
        auto [a, b] = Q[i + j];
        ++z;
        vector<N> line;
        auto visit = [&](auto &&go, U i) -> U {
          if (s.ts[i] == s.stamp)
            return s.val[i];
          s.ts[i] = s.stamp;
          auto [t, a, b] = G[i];
          if (t == 2 && !(r[a][j / 64] >> (j % 64) & 1))
            return s.val[i] = go(go, b);
          if (t == 2 && !(r[b][j / 64] >> (j % 64) & 1))
            return s.val[i] = go(go, a);
          if (t) {
            a = go(go, a);
            b = go(go, b);
          }
          line.push_back({t, a, b});
          return s.val[i] = line.size() - 1;
        };
        s.stamp++;
        visit(visit, G.size() - 1);
        vector<int> p(line.size());
        auto evaluate = [&](U ban) {
          int l = 0;
          for (auto [t, x, y] : line) {
            p[l++] = t == 2           ? min(p[x], p[y])
                     : t == 1         ? min(1000, p[x] + p[y])
                     : (x | y) == ban ? 1000
                                      : 1;
          }
          return p.back();
        };
        int best = evaluate(0), lim = 88 - cost[a] - cost[b];
        hist[2 * best - lim]++;
        if (best * 2 > lim)
          continue;
        q++;
        vector<U> trace;
        auto pick = [&](auto &&go, U i) -> void {
          auto [t, x, y] = line[i];
          if (!t)
            trace.push_back(x | y);
          else if (t == 2)
            go(go, p[x] < p[y] ? x : y);
          else {
            go(go, x);
            go(go, y);
          }
        };
        pick(pick, line.size() - 1);
        bool ok = true;
        for (U e : trace)
          if (evaluate(e) + best > lim) {
            ok = false;
            break;
          }
        if (ok) {
          jj++;
          cout << a << " " << b << " " << best << " " << lim << "\n";
        }
      }
  }
  cerr << Q.size() << " " << z << " " << q << " " << jj << endl;
  for (auto [k, v] : hist)
    cerr << k << ":" << v << " ";
  cerr << endl;
}
