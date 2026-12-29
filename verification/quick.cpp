#include <bits/stdc++.h>
using namespace std;
int s[114][114];
int countR(int a, int b, int c, int d) {
  return s[b][d] - s[b][c] - s[a][d] + s[a][c];
}
unordered_map<unsigned, int> memo;
vector<array<int, 4>> nodes;
int tree(int a, int b, int c, int d, int h) {
  int n = countR(a, b, c, d);
  if (n < 2)
    return 0;
  if (n > (1 << h))
    return -1;
  while (!countR(a, a + 1, c, d))
    ++a;
  while (!countR(a, b, c, c + 1))
    ++c;
  while (!countR(b - 1, b, c, d))
    --b;
  while (!countR(a, b, d - 1, d))
    --d;
  unsigned z = (((unsigned(h) * 128 + a) * 128 + b) * 128 + c) * 128 + d;
  if (auto v = memo.find(z); v != memo.end())
    return v->second;
  for (int dim : {0, 1}) {
    int l = (dim ? c : a) + 1, r = (dim ? d : b) - 1;
    while (l <= r) {
      int t = (l + r) / 2;
      int i = dim ? tree(a, b, c, t, h - 1) : tree(a, t, c, d, h - 1);
      if (i < 0) {
        r = t - 1;
        continue;
      }
      int j = dim ? tree(a, b, t, d, h - 1) : tree(t, b, c, d, h - 1);
      if (j < 0) {
        l = t + 1;
        continue;
      }
      nodes.push_back({dim, t, i, j});
      return memo[z] = nodes.size();
    }
  }
  return memo[z] = -1;
}
int main() {
  int n;
  while (cin >> n) {
    memset(s, 0, sizeof s);
    nodes.clear();
    memo.clear();
    for (int i = 0; i < n; i++) {
      int x, y;
      cin >> x >> y;
      assert(x >= 0 && x <= 112 && y >= 0 && y <= 112);
      s[x + 1][y + 1] = 1;
    }
    for (int i = 1; i <= 113; i++)
      for (int j = 1; j <= 113; j++)
        s[i][j] += s[i - 1][j] + s[i][j - 1] - s[i - 1][j - 1];
    int rt = tree(0, 113, 0, 113, 13);
    assert(rt > 0);
    function<void(int)> write = [&](int k) {
      if (!k) {
        cout << "-1 ";
        return;
      }
      auto [a, t, l, r] = nodes[k - 1];
      cout << a << " " << t << " ";
      write(l);
      write(r);
    };
    write(rt);
    cout << endl;
    cerr << n << " labels, " << memo.size() << " rectangles" << endl;
  }
}
