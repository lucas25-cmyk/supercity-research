#include "solver.h"
struct Diagram {
  vector<N> g;
  U root;
  vector<int> d;
  Diagram(const char *s) {
    ifstream f(s);
    f >> root;
    int v;
    U a, b;
    while (f >> v >> a >> b) {
      d.push_back(g.size() < 2 ? g.size() == 1 ? 0 : 99 : min(d[a], d[b] + 1));
      g.push_back({v - 81, a, b});
    }
  }
  bool check(U s) const {
    U i = root;
    while (i > 1) {
      auto [v, a, b] = g[i];
      i = (s >> v & 1) ? b : a;
    }
    return i;
  }
  vector<U> generate(int k) {
    vector<U> ans;
    function<void(U, U, int)> rec = [&](U i, U s, int k) {
      if (d[i] > k)
        return;
      if (i == 1) {
        function<void(U, U, int)> extra = [&](U a, U b, int d) {
          if (!d) {
            ans.push_back(a);
            return;
          }
          while (b) {
            U x = b & -b;
            b -= x;
            extra(a | x, b, d - 1);
          }
        };
        extra(s, ~s, k);
        return;
      }
      auto [v, l, h] = g[i];
      rec(l, s, k);
      rec(h, s | (1u << v), k - 1);
    };
    rec(root, 0, k);
    sort(ans.begin(), ans.end());
    ans.erase(unique(ans.begin(), ans.end()), ans.end());
    return ans;
  }
};
