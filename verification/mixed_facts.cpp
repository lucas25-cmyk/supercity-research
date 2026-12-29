#include "adds.h"
int main() {
  ifstream f("raw", ios::binary);
  U n;
  f.read((char *)&n, 4);
  vector<N> g(n + 1);
  f.read((char *)g.data(), (n + 1) * sizeof(N));
  assert(f);
  vector<U> w(n + 1);
  w[0] = 99999;
  for (U i = 2; i <= n; i++) {
    auto [t, a, b] = g[i];
    w[i] = !t       ? (a < 81 || a == 83 || b == 83 ? 99999 : 1)
           : t == 1 ? min<U>(99999, w[a] + w[b])
                    : min(w[a], w[b]);
  }
  cout << "avoid 83 " << w.back() << endl;
  assert(w.back() == 30);
  Add cf("cf8");
  U r, cost, k;
  ifstream in("cf8");
  in >> r >> cost >> k;
  assert(in && r == cf.root && cost == 51);
  cout << "eight core " << cost << endl;
  Add F("A10");
  int records[10][8];
  memset(records, 127, sizeof records);
  auto go = [&](auto &&go, int j, int k, U mask) -> void {
    if (k >= 8) {
      int t = __builtin_popcount(mask >> 25);
      records[k][t] = min(records[k][t], F.cost(mask));
    }
    if (k < 9)
      for (int i = j; i < 32; i++)
        go(go, i + 1, k + 1, mask | (1u << i));
  };
  go(go, 0, 0, 0);
  for (int m : {8, 9}) {
    for (int t = 6; t >= 0; t--)
      records[m][t] = min(records[m][t], records[m][t + 1]);
    cout << "outside " << m;
    for (int t = 0; t <= 3; t++)
      cout << " " << records[m][t];
    cout << endl;
  }
  assert(records[8][0] >= 5 && records[8][1] >= 6 && records[9][0] >= 1 &&
         records[9][2] >= 3 && records[9][3] >= 6);

  Add c("che13");
  Diagram d("z14");
  vector<U> v = d.generate(10);
  int mn = 100, miss[32];
  fill(miss, miss + 32, 99);
  for (U s : v) {
    U w = c.cost(s);
    mn = min<int>(mn, w);
    for (U j = 0; j < 32; j++)
      if (!(s >> j & 1))
        miss[j] = min<int>(miss[j], w);
  }
  assert(mn == 25 && miss[2] == 36 && miss[23] == 34 && miss[24] == 34);
  cout << "min " << mn << endl;
  for (int i = 0; i < 32; i++)
    if (miss[i] > mn)
      cout << "missing " << i + 81 << " " << miss[i] << endl;
}
