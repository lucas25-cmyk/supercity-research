#include "solver.h"
using B = unsigned long long __attribute__((vector_size(64)));
vector<pair<U, U>> Q;
map<U, set<U>> opt;
void make(string source, int upper, int stage) {
  Solver s(source, upper);
  auto &G = s.G;
  vector<B> r(G.size());
  ofstream fout("batch" + to_string(stage), ios::binary);
  long total = 0;
  int maxg = 0;
  for (int i = 0; i < Q.size(); i += 512) {
    int n = min<int>(512, Q.size() - i);
    B grid[32][32] = {};
    for (int j = 0; j < n; j++) {
      auto [a, b] = Q[i + j];
      if (stage < 2) {
        for (U x = (stage == 0 ? a : b); x; x &= x - 1)
          for (U y = x & (x - 1); y; y &= y - 1)
            grid[__builtin_ctz(x)][__builtin_ctz(y)][j / 64] |= 1ull
                                                                << (j % 64);
      } else {
        for (U v : {a, b})
          for (U x : opt[v])
            grid[__builtin_ctz(x)][31 - __builtin_clz(x)][j / 64] |=
                1ull << (j % 64);
      }
    }
    for (int j = 2; j < G.size(); j++) {
      auto [t, a, b] = G[j];
      r[j] = t == 1   ? r[a] & r[b]
             : t == 2 ? r[a] | r[b]
                      : grid[__builtin_ctz(a)][__builtin_ctz(b)];
    }
    for (int j = 0; j < n; j++) {
      vector<N> line(2);
      map<tuple<U, U, U>, U> hash;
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
          if (a == b)
            return s.val[i] = a;
          if (b < a)
            swap(a, b);
        }
        U &v = hash[{t, a, b}];
        if (!v) {
          v = line.size();
          line.push_back({t, a, b});
        }
        return s.val[i] = v;
      };
      s.stamp++;
      U root =
          (r.back()[j / 64] >> (j % 64) & 1) ? visit(visit, G.size() - 1) : 0;
      U k = line.size() - 2;
      total += k;
      maxg = max<int>(maxg, k);
      fout.write((char *)&root, 4);
      fout.write((char *)&k, 4);
      fout.write((char *)(line.data() + 2), 12 * k);
    }
  }
  cerr << stage << " count " << Q.size() << " gates " << total << " max "
       << maxg << endl;
}
int main() {
  ifstream in("edges10");
  string t;
  while (getline(in, t)) {
    stringstream ss(t);
    U g, p, c, e;
    ss >> g >> c;
    for (U x = g; x; x &= x - 1)
      for (U y = x & (x - 1); y; y &= y - 1)
        opt[g].insert((x & -x) | (y & -y));
    while (ss >> e >> p)
      if (p >= 1000)
        opt[g].erase(e);
  }
  while (getline(cin, t)) {
    stringstream ss(t);
    U a, b;
    ss >> a >> b;
    Q.emplace_back(a, b);
  }
  make("raw", 45, 0);
  make("raw", 45, 1);
  make("raw111", 19, 2);

}
