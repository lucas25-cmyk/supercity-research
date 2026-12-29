#include "right_rows.h"
int main() {
  Diagram D("z14");
  Add prices("che13");
  auto X = read(10);
  map<U, Row *> ref;
  for (auto &x : X)
    ref[x.v] = &x;
  U i, j, n;
  int a, b;
  long calls = 0, all = 0, yes = 0, pre = 0, pcnt = 0, post = 0;
  while (cin >> i >> j >> n >> a >> b) {
    U f = ~(i | j);
    Row &x = *ref[i], &y = *ref[j];
    U h = i & j;
    int a0 = x.c + y.c;
    if (a0 + 24 > 90)
      b = min(b, 11);
    if (b < 10)
      continue;
    if (b <= 11 && pc(f & ((1u << 25) - 1)) < 9)
      continue;
    ++pcnt;
    auto go = [&](auto &&go, U root, U m, int k) -> void {
      if (k + D.d[root] > b)
        return;
      ++calls;
      if (root == 1) {
        if (k < a)
          abort();
        all++;
        U z = ~(m | n);
        if (pc(z) <= 14 && !D.check(z))
          return;
        pre++;
        int cost = pc(z) <= 13 ? prices.cost(z) : 24;
        if (cost > 45)
          cost = 46;
        int cap = 90 + ((12 - k) * (pc(z))) - ((12 - k) * (13 - k)) / 2;
        if (cost + a0 > cap)
          return;
        yes++;
        U u = z & i, v = z & j;
        int available = pc(z) * (pc(z) - 1) / 2 - pc(u) * pc(v);
        for (auto t : x.edges)
          if (!(t & ~z))
            available--;
        for (auto t : y.edges)
          if (!(t & ~z))
            available--;
        if (available < cost)
          return;
        ++post;
        cout << m << " " << i << " " << j << " " << z << "\n";
        return;
      }
      auto [v, l, r] = D.g[root];
      go(go, l, m, k);
      if (f >> v & 1)
        go(go, r, m | (1u << v), k + 1);
    };
    go(go, D.root, 0, 0);
    if (pcnt % 50000 == 0)
      cerr << pcnt << " " << calls << " " << all << " " << pre << " " << yes
           << " " << post << endl;
  }
  cerr << pcnt << " " << calls << " " << all << " " << pre << " " << yes << " "
       << post << endl;
}
