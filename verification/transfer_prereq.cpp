#include "solver.h"
int main() {
  ifstream f("raw111", ios::binary);
  U n;
  f.read((char *)&n, 4);
  vector<N> G(n + 1);
  f.read((char *)G.data(), (n + 1) * 12);
  vector<U> p(n + 1);
  p[0] = 1e6;
  for (U i = 2; i <= n; i++) {
    auto [t, a, b] = G[i];
    p[i] = t == 1 ? min(p[a] + p[b], 1000000u) : t == 2 ? min(p[a], p[b]) : 1;
  }
  cout << "min on 111 " << p.back() << endl;
  ifstream h("edges10");
  string s;
  vector<pair<int, int>> v;
  while (getline(h, s)) {
    int x, y;
    stringstream l(s);
    l >> x >> y;
    v.emplace_back(x, y);
  }
  int m = 100;
  for (auto [x, y] : v)
    for (auto [a, b] : v)
      if (x < a && !(x & a))
        m = min(m, y + b);
  cout << "ten pair min " << m << endl;
}
