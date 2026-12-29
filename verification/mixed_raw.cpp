#include "solver.h"
int main() {
  ios::sync_with_stdio(0);
  cin.tie(0);
  int n;
  cin >> n;
  vector<N> g(n + 1);
  for (auto &[t, a, b] : g)
    cin >> t >> a >> b;
  cout.write((char *)&n, 4);
  cout.write((char *)g.data(), g.size() * sizeof(N));
}
