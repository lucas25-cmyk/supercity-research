#include "window_rows.h"
using Wide = unsigned long long __attribute__((vector_size(64)));
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  auto X = read(10), Y = read(11);
  unordered_map<U, Row *> M;
  for (auto &x : X)
    M[x.v] = &x;
  for (auto &x : Y)
    M[x.v] = &x;
  Solver s("raw", 41);
  auto &G = s.G;
  vector<Wide> m(G.size());
  array<U, 3> w;
  vector<array<U, 3>> W;
  while (cin >> w[0] >> w[1] >> w[2])
    W.push_back(w);
  cerr << W.size() << endl;
  long hit[4] = {};
  for (int i = 0; i < W.size(); i += 512) {
    int n = min<int>(512, W.size() - i);
    int sum[512] = {};
    for (int t = 0; t < 3; t++) {
      Wide a[32][32] = {};
      for (int j = 0; j < n; j++) {
        auto w = W[i + j];
        U x = w[t], y = w[(t + 1) % 3], z = w[(t + 2) % 3];
        auto l1 = M.find(y), l2 = M.find(z);
        for (U l = x; l; l &= l - 1) {
          U b = l & -l;
          int k = __builtin_ctz(l);
          U u = (b & y ? z : 0) | (b & z ? y : 0);
          if (l1 != M.end())
            u |= l1->second->E[k];
          if (l2 != M.end())
            u |= l2->second->E[k];
          for (U r = (l ^ b) & ~u; r; r &= r - 1)
            a[k][__builtin_ctz(r)][j / 64] |= 1ull << (j % 64);
        }
      }
      for (int j = 2; j < G.size(); j++) {
        auto [o, b, c] = G[j];
        m[j] = o == 1   ? m[b] & m[c]
               : o == 2 ? m[b] | m[c]
                        : a[__builtin_ctz(b)][__builtin_ctz(c)];
      }
      for (int j = 0; j < n; j++) {
        if (sum[j] > 89)
          continue;
        ++s.stamp;
        auto go = [&](auto &&go, U id) -> int {
          if (s.ts[id] == s.stamp)
            return s.val[id];
          s.ts[id] = s.stamp;
          if (!(m[id][j / 64] >> (j % 64) & 1))
            return s.val[id] = 999;
          auto [o, b, c] = G[id];
          return s.val[id] = o == 0   ? 1
                             : o == 1 ? min(999, go(go, b) + go(go, c))
                                      : min(go(go, b), go(go, c));
        };
        sum[j] += go(go, G.size() - 1);
        if (sum[j] <= 89)
          hit[t]++;
      }
    }
    for (int j = 0; j < n; j++) {
      auto [x, y, z] = W[i + j];
      int a = pc(x) - 10, b = pc(y) - 10, c = pc(z) - 10;
      if (sum[j] > 90 - a * b - a * c - b * c)
        continue;
      hit[3]++;
      cout << x << " " << y << " " << z << "\n";
    }
  }
  for (auto i : hit)
    cerr << i << " ";
  cerr << endl;
}
