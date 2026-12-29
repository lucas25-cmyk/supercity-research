#include "adds.h"
int main() {
  Diagram D("z14");
  Add F("A10");
  vector<U> V[4];
  auto go = [&](auto &&go, int i, U s, int k) -> void {
    if (k == 9) {
      U c = F.cost(s);
      if (c == 1 || c == 2 || (c == 3 && __builtin_popcount(s >> 25) >= 2))
        V[c].push_back(s);
      return;
    }
    if (i == 32)
      return;
    go(go, i + 1, s, k);
    go(go, i + 1, s | (1u << i), k + 1);
  };
  go(go, 0, 0, 0);
  for (int i = 1; i <= 3; i++)
    cerr << "cost " << i << ": " << V[i].size() << endl;
  for (int h = 2; h <= 3; h++) {
    long cnt = 0, dis = 0, ok = 0;
    for (int l : {1, 2, 3})
      for (int m = l; m <= 3; m++) {
        if (h == 2 ? l + m > 3 : l != 3)
          continue;
        for (auto p : V[l])
          for (auto q : V[m])
            if ((l != m || p < q) && !(p & q)) {
              dis++;
              U w = ~(p | q);
              for (U mask = w; mask; mask = (mask - 1) & w)
                if (__builtin_popcount(mask) == h) {
                  if (!D.check(w ^ mask))
                    continue;
                  cnt++;
                  if (!D.check(p | mask) || !D.check(q | mask))
                    continue;
                  ok++;
                  cout << (w ^ mask) << " " << (p | mask) << " " << (q | mask)
                       << " " << mask << "\n";
                }
            }
      }
    cerr << "h " << h << " disjoint " << dis << " isolated " << cnt
         << " support " << ok << endl;
    assert(!ok);
  }
}
