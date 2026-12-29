#include <bits/stdc++.h>
using namespace std;
const int N = 112;
int cnum[N + 1], s[N + 2][N + 2], u[N + 2][N + 2], edge[N + 1][N + 1];
int area(int z[][N + 2], int a, int b, int c, int d) {
  return z[b][d] - z[b][c] - z[a][d] + z[a][c];
}
unsigned id(int h, int a, int b, int c, int d) {
  return (((unsigned(h) * 128 + a) * 128 + b) * 128 + c) * 128 + d;
}
int log2c(int x) { return x <= 1 ? 0 : 32 - __builtin_clz(x - 1); }
unordered_map<unsigned, bool> mem[2];
// For a fixed set, test whether a depth h tree exists. With flag=0 keep
// all labels, with flag=1 drop every variable label. Both are independent
// of the eventual choice of variables. A bounding box and the leaf count
// suffice in easy cases. Otherwise the low side is monotone increasing in
// its cut and the high side decreasing, so binary search suffices.
template <int flag> bool test(int a, int b, int c, int d, int h) {
  auto p = flag ? u : s;
  int size = area(p, a, b, c, d);
  if (size < 2)
    return true;
  if (size > (1 << h))
    return false;
  while (!area(p, a, a + 1, c, d))
    a++;
  while (!area(p, a, b, c, c + 1))
    c++;
  while (!area(p, b - 1, b, c, d))
    b--;
  while (!area(p, a, b, d - 1, d))
    d--;
  if (log2c(b - a) + log2c(d - c) <= h)
    return true;
  unsigned key = id(h, a, b, c, d);
  auto f = mem[flag].find(key);
  if (f != mem[flag].end())
    return f->second;
  for (int q = 0; q <= 1; q++) {
    int l = a + 1, r = b - 1;
    while (l <= r) {
      int k = (l + r) / 2;
      if (!(q ? test<flag>(c, d, a, k, h - 1)
              : test<flag>(a, k, c, d, h - 1))) {
        r = k - 1;
        continue;
      }
      if (!(q ? test<flag>(c, d, k, b, h - 1)
              : test<flag>(k, b, c, d, h - 1))) {
        l = k + 1;
        continue;
      }
      return mem[flag][key] = 1;
    }
    swap(a, c);
    swap(b, d);
  }
  return mem[flag][key] = 0;
}
unordered_map<unsigned, int> memo;
vector<array<int, 3>> gate(2);
map<array<int, 3>, int> cache;
int g(int op, int x, int y) {
  if (x > y)
    swap(x, y);
  if (x == y)
    return x;
  if (x == 0)
    return op == 1 ? 0 : y;
  if (x == 1)
    return op == 1 ? y : 1;
  array<int, 3> key = {op, x, y};
  auto f = cache.find(key);
  if (f != cache.end())
    return f->second;
  int j = gate.size();
  gate.push_back(key);
  return cache[key] = j;
}
int AND(int x, int y) { return g(1, x, y); }
int OR(int x, int y) { return g(2, x, y); }
// In an unresolved rectangle take an OR over all nonconstant cuts of
// the AND of the two child circuits. Slice on x then y. A cut whose
// mandatory points cannot fit can never help. Trim only empty lines.
int calc(int a, int b, int c, int d, int h) {
  if (test<0>(a, b, c, d, h))
    return 1;
  if (!test<1>(a, b, c, d, h))
    return 0;
  while (!area(s, a, a + 1, c, d))
    a++;
  while (!area(s, a, b, c, c + 1))
    c++;
  while (!area(s, b - 1, b, c, d))
    b--;
  while (!area(s, a, b, d - 1, d))
    d--;
  unsigned key = id(h, a, b, c, d);
  auto f = memo.find(key);
  if (f != memo.end())
    return f->second;
  if (!h) {
    // At depth zero track "all so far droppable" and "at most one kept".
    int zero = 1, one = 1;
    for (int i = a; i < b; i++)
      for (int j = c; j < d; j++)
        if (area(s, i, i + 1, j, j + 1)) {
          int v = edge[i][j];
          one = OR(zero, AND(one, v));
          zero = AND(zero, v);
        }
    return memo[key] = one;
  }
  int ans = 0;
  for (int q = 0; q < 2; q++) {
    for (int k = a + 1; k < b; k++) {
      if (!(q ? test<1>(c, d, a, k, h - 1) : test<1>(a, k, c, d, h - 1)))
        break;
      if (!(q ? test<1>(c, d, k, b, h - 1) : test<1>(k, b, c, d, h - 1)))
        continue;
      int left = q ? calc(c, d, a, k, h - 1) : calc(a, k, c, d, h - 1);
      int right = q ? calc(c, d, k, b, h - 1) : calc(k, b, c, d, h - 1);
      ans = OR(ans, AND(left, right));
    }
    swap(a, c);
    swap(b, d);
  }
  return memo[key] = ans;
}
int main() {
  for (int i = 0; i < N; i++)
    cnum[i] = (i < 9 || i >= 80);
  for (int x = 0; x <= N; x++)
    for (int y = 0; y <= N; y++) {
      int i = x, j = N - 1 - y;
      bool live = i <= j || (x == N && y == N);
      bool can = i < j && cnum[i] && cnum[j];
      if (can) {
        edge[x][y] = gate.size();
        gate.push_back({0, i + 1, j + 1});
      }
      s[x + 1][y + 1] = s[x][y + 1] + s[x + 1][y] - s[x][y] + live;
      u[x + 1][y + 1] = u[x][y + 1] + u[x + 1][y] - u[x][y] + (live && !can);
    }
  int root = calc(0, N + 1, 0, N + 1, 13);
  cerr << mem[0].size() << " " << mem[1].size() << " " << memo.size() << " "
       << gate.size() << " " << root << endl;
  cout << gate.size() << " " << root << "\n";
  for (auto [t, i, j] : gate)
    cout << t << " " << i << " " << j << "\n";
}
