#include "right_rows.h"
using Wide = unsigned long long __attribute__((vector_size(64)));
int main() {
  auto X = read(10);
  map<U, Row *> ref;
  for (auto &x : X)
    ref[x.v] = &x;
  struct T {
    U m, i, j, z, q;
    U p[3];
  };
  vector<T> W;
  T w;
  while (cin >> w.m >> w.i >> w.j >> w.z >> w.q >> w.p[0] >> w.p[1] >> w.p[2])
    W.push_back(w);
  assert(!W.empty());
  int passed = 0;
  Solver g("raw", 45);
  auto &G = g.G;
  vector<Wide> V(G.size());
  for (int l = 0; l < 3; l++) {
    for (int k = 0; k < W.size(); k += 512) {
      int d = min<int>(512, W.size() - k);
      Wide edges[32][32] = {};
      for (int t = 0; t < d; t++) {
        auto [m, i, j, z, q, p] = W[k + t];
        U cols[] = {i, j, z};
        U r = cols[l], u = cols[(l + 1) % 3], v = cols[(l + 2) % 3];
        for (U a = r; a; a &= a - 1) {
          int b = __builtin_ctz(a);
          U e = 1u << b;
          U ban = ((e & u) ? v : 0) | ((e & v) ? u : 0);
          if (l != 0)
            ban |= ref[i]->E[b];
          if (l != 1)
            ban |= ref[j]->E[b];
          for (U s = (a - e) & ~ban; s; s &= s - 1)
            edges[b][__builtin_ctz(s)][t / 64] |= 1ull << (t % 64);
        }
      }
      for (int s = 2; s < G.size(); s++) {
        auto [op, a, b] = G[s];
        V[s] = op == 1   ? V[a] & V[b]
               : op == 2 ? V[a] | V[b]
                         : edges[__builtin_ctz(a)][__builtin_ctz(b)];
      }
      for (int t = 0; t < d; t++) {
        ++g.stamp;
        auto rec = [&](auto &&rec, U r) -> int {
          if (g.ts[r] == g.stamp)
            return g.val[r];
          g.ts[r] = g.stamp;
          if (!((V[r][t / 64] >> (t % 64)) & 1))
            return g.val[r] = 999;
          auto [op, a, b] = G[r];
          return g.val[r] = op == 0   ? 1
                            : op == 1 ? rec(rec, a) + rec(rec, b)
                                      : min(rec(rec, a), rec(rec, b));
        };
        W[k + t].p[l] = rec(rec, G.size() - 1);
      }
    }
  }
  for (auto [m, i, j, z, q, p] : W)
    if (q >= p[0] + p[1] + p[2]) {
      ++passed;
      cout << m << " " << i << " " << j << " " << z << " " << q << " " << p[0]
           << " " << p[1] << " " << p[2] << "\n";
    }
  cerr << "passed " << passed << endl;
  return passed ? 1 : 0;
}