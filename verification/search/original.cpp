// Direct binary circuit, without pruning or folding gates.
#include "solver.h"
using Block = uint64_t __attribute__((vector_size(64)));
int main() {
  ifstream src("raw", ios::binary);
  U n;
  src.read((char *)&n, 4);
  vector<N> g(n + 1);
  src.read((char *)g.data(), 12 * (n + 1));
  assert(src && n == 19955398);
  vector<Block> m(n + 1);
  m[1] = ~Block{};
  vector<array<U, 3>> W;
  U a, b, c;
  while (cin >> a >> b >> c) {
    assert(__builtin_popcount(a | b | c) == 21 && !((a | b | c) & 0x01800000) &&
           !(a & b & c));
    W.push_back({a, b, c});
  }
  assert(cin.eof() && W.size() == 84603);
  for (int t = 0; t < W.size(); t += 512) {
    int k = min<int>(512, W.size() - t);
    Block E[32][32] = {};
    for (int j = 0; j < k; j++) {
      auto [x, y, z] = W[t + j];
      for (int l = 0; l < 32; l++)
        for (int r = l + 1; r < 32; r++)
          if ((y >> l & 1) && (y >> r & 1) && !((x >> l & 1) && (z >> r & 1)) &&
              !((z >> l & 1) && (x >> r & 1)))
            E[l][r][j / 64] |= 1ull << (j % 64);
    }
    for (int i = 2; i <= n; i++) {
      auto [o, x, y] = g[i];
      if (o == 1)
        m[i] = m[x] & m[y];
      else if (o == 2)
        m[i] = m[x] | m[y];
      else
        m[i] = x < 81 ? Block{} : E[x - 81][y - 81];
    }
    for (int j = 0; j < k; j++)
      assert(!(m[n][j / 64] >> (j % 64) & 1));
  }
  cout << n + 1 << " nodes. All " << W.size()
       << " records fail on graph two.\n";
}
