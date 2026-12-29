// Evaluate the restricted trees on 512 candidate triples at a time.
#include "solver.h"
using Wide = unsigned long long __attribute__((vector_size(64)));
int main(int argc, char **argv) {
  int cap = atoi(argv[1]);
  Solver s("raw", cap);
  auto &G = s.G;
  vector<Wide> m(G.size());
  vector<array<U, 3>> W;
  array<U, 3> g;
  while (cin >> g[0] >> g[1] >> g[2])
    W.push_back(g);
  cerr << W.size() << endl;
  for (int t = 0; t < 3; t++) {
    vector<array<U, 3>> V;
    for (int i = 0; i < W.size(); i += 512) {
      Wide a[32][32] = {};
      int n = min<int>(512, W.size() - i);
      for (int j = 0; j < n; j++) {
        auto w = W[i + j];
        U x = w[t], y = w[(t + 1) % 3], z = w[(t + 2) % 3];
        for (U l = x; l; l &= l - 1) {
          U b = l & -l;
          for (U r = (l ^ b) & ~((b & y ? z : 0) | (b & z ? y : 0)); r;
               r &= r - 1)
            a[__builtin_ctz(l)][__builtin_ctz(r)][j / 64] |= 1ull << (j % 64);
        }
      }
      for (int j = 2; j < G.size(); j++) {
        auto [o, b, c] = G[j];
        m[j] = o == 1   ? m[b] & m[c]
               : o == 2 ? m[b] | m[c]
                        : a[__builtin_ctz(b)][__builtin_ctz(c)];
      }
      for (int j = 0; j < n; j++)
        if (m.back()[j / 64] >> (j % 64) & 1)
          V.push_back(W[i + j]);
    }
    W.swap(V);
    cerr << t << " " << W.size() << " " << clock() / 1e6 << endl;
  }
  for (auto [x, y, z] : W)
    cout << x << " " << y << " " << z << "\n";
}
