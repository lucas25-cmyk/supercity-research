#include <bits/stdc++.h>
using namespace std;
using U = uint32_t;
using LL = uint64_t;
struct N {
  int t;
  U a, b;
};
struct Solver {
  vector<N> G;
  vector<U> ts;
  vector<int> val;
  U stamp = 0;
  Solver(string file, int cap, U allowed = ~0u) {
    ifstream f(file, ios::binary);
    U n;
    f.read((char *)&n, 4);
    vector<N> C(n + 1);
    f.read((char *)C.data(), (n + 1) * sizeof(N));
    vector<int> w(n + 1), out(n + 1, 999999);
    w[0] = 1e6;
    vector<U> idx(n + 1);
    idx[1] = 1;
    for (U i = 2; i <= n; i++) {
      auto [t, a, b] = C[i];
      w[i] = !t       ? (a < 81 || !(allowed >> (a - 81) & 1) ||
                                 !(allowed >> (b - 81) & 1)
                             ? 100000
                             : 1)
             : t == 1 ? min(w[a] + w[b], 1000000)
                      : min(w[a], w[b]);
    }
    out[n] = 0;
    for (U i = n; i >= 2; i--) {
      auto [t, a, b] = C[i];
      if (!t || w[i] + out[i] > cap)
        continue;
      out[a] = min(out[a], out[i] + (t == 1 ? w[b] : 0));
      out[b] = min(out[b], out[i] + (t == 1 ? w[a] : 0));
    }
    G.resize(2);
    for (U i = 2; i <= n; i++) {
      if (out[i] + w[i] > cap)
        continue;
      auto [t, a, b] = C[i];
      if (!t) {
        a = 1u << (a - 81);
        b = 1u << (b - 81);
      } else {
        if (w[a] < w[b])
          swap(a, b);
        a = idx[a];
        b = idx[b];
        if (!a || !b) {
          idx[i] = a + b;
          continue;
        }
      }
      idx[i] = G.size();
      G.push_back({t, a, b});
    }
    cerr << "size " << G.size() << " root " << idx[n] << endl;
    ts.resize(G.size());
    val.resize(G.size());
  }
};
