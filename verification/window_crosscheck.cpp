// Second census. Partition right supports by their low 15 bits.
// Enumerate compatible buckets by submask iteration, then try pairs directly.
// The sparse closure stores only attained 24-site cores. Each core has
// a bitset of allowed tails, grown at every coordinate independently.
#include <bits/stdc++.h>
using namespace std;
using U = uint32_t;
using L = uint64_t;
using Tail = bitset<256>;
using Map = unordered_map<U, Tail>;
constexpr U low = 32767u, core = (1u << 24) - 1;
vector<U> readfile(string name) {
  ifstream in(name);
  vector<U> v;
  U x;
  while (in >> x)
    v.push_back(x);
  return v;
}
int main() {
  vector<U> X = readfile("s10"), Y = readfile("s11");
  assert(X.size() == 9579 && Y.size() == 504721);
  Tail tails[256];
  for (U m = 0; m < 256; m++)
    for (U t = 0; t < 256; t++)
      if ((m & t) == m)
        tails[m].set(t);
  L prev = 0;
  Map prior;
  auto count = [&](vector<U> &a, vector<U> &b, int size) {
    vector<vector<U>> B(1u << 15);
    for (U y : b)
      B[y & low].push_back(y);
    Map levels[25];
    L pairs = 0;
    for (U x : a) {
      U rem = low & ~x;
      for (U i = rem;; i = (i - 1) & rem) {
        for (U y : B[i])
          if (!(x & y) && (&a != &b || x > y)) {
            U m = x | y;
            ++pairs;
            levels[__builtin_popcount(m & core)][m & core].set(m >> 24);
          }
        if (!i)
          break;
      }
    }
    L n = 0;
    int bin[] = {1, 9, 36, 84, 126, 126, 84, 36, 9, 1};
    for (int k = 0; k <= 24; k++)
      for (auto &[m, h] : levels[k]) {
        Tail full;
        for (int t = 0; t < 256; t++)
          if (h.test(t))
            full |= tails[t];
        for (U z = core ^ m; z; z &= z - 1)
          levels[k + 1][m | (z & -z)] |= full;
        auto &p = prior[m];
        Tail extra = full & ~p;
        p |= full;
        if (extra.none())
          continue;
        for (int t = 0; t < 256; t++)
          if (extra[t]) {
            int d = k + __builtin_popcount(t);
            if (d <= 30 || (d == 31 && !(m & 4)))
              for (int l = 0; l <= 9; l++)
                if (d + l >= size + 9)
                  n += bin[l];
          }
      }
    cout << size << " " << pairs << " " << n << endl;
    prev += n;
  };
  count(X, X, 20);
  count(X, Y, 21);
  count(Y, Y, 22);
  assert(prev == 1541760683ull);
  cout << "Total " << prev << endl;
}
