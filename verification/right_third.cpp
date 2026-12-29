#include "right_rows.h"
using Wide = unsigned long long __attribute__((vector_size(64)));
int main(int argc, char **argv) {
  auto X = read(10);
  map<U, Row *> ref;
  for (auto &x : X)
    ref[x.v] = &x;
  struct T {
    U m, i, j, z;
  };
  vector<T> W;
  T w;
  int cap = 0;
  while (cin >> w.m >> w.i >> w.j >> w.z) {
    auto [m, i, j, z] = w;
    int r = 12 - pc(m),
        h = 90 + r * pc(z) - r * (r + 1) / 2 - ref[i]->c - ref[j]->c;
    cap = max(cap, h);
    W.push_back(w);
  }
  cerr << W.size() << " cap " << cap << endl;
  assert(!W.empty() && cap <= 45);
  Solver g("raw", cap);
  auto &G = g.G;
  vector<Wide> V(G.size());
  int q = 0;
  for (int k = 0; k < W.size(); k += 512) {
    int d = min<int>(512, W.size() - k);
    Wide edges[32][32] = {};
    for (int t = 0; t < d; t++) {
      auto [m, i, j, z] = W[k + t];
      auto &x = *ref[i], &y = *ref[j];
      for (U l = z; l; l &= l - 1) {
        int a = __builtin_ctz(l);
        U e = 1u << a;
        for (U r = (l - e) &
                   ~(x.E[a] | y.E[a] | ((i & e) ? j : 0) | ((j & e) ? i : 0));
             r; r &= r - 1)
          edges[a][__builtin_ctz(r)][t / 64] |= 1ull << (t % 64);
      }
    }
    for (int s = 2; s < G.size(); s++) {
      auto [op, a, b] = G[s];
      V[s] = op == 1   ? V[a] & V[b]
             : op == 2 ? V[a] | V[b]
                       : edges[__builtin_ctz(a)][__builtin_ctz(b)];
    }
    for (int t = 0; t < d; t++)
      if ((V.back()[t / 64] >> (t % 64)) & 1) {
        auto [m, i, j, z] = W[k + t];
        cout << m << " " << i << " " << j << " " << z << "\n";
        q++;
      }
  }
  cerr << "passed " << q << endl;
}
