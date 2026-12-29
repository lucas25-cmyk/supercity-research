#include "lists.h"
struct Add {
  vector<N> g;
  U root;
  Add(const char *s) {
    ifstream f(s);
    U a, b;
    int v;
    f >> root >> a >> b;
    g.resize(128);
    while (f >> v >> a >> b)
      g.push_back({v - 81, a, b});
    assert(root < g.size() && root > 127);
  }
  int cost(U m) const {
    U x = root;
    while (x >= 128) {
      auto [i, a, b] = g[x];
      x = (m >> i & 1) ? b : a;
    }
    return x ? x - 1 : 99;
  }
};
