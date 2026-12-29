// For each tail mask and each core-size allowance, minimize price.
#include "adds.h"
int main(int argc, char **argv) {
  Add f(argv[1]);
  // for each node ID at tail record min # core to reach it
  vector<int> d(f.g.size(), 99), t(f.g.size(), 99);
  d[f.root] = 0;
  for (int i = f.g.size() - 1; i >= 128; i--) {
    auto [j, l, r] = f.g[i];
    if (j < 24) {
      d[l] = min(d[l], d[i]);
      if ((j != 2 || argc < 3) && (j != 23 || argc < 4))
        d[r] = min(d[r], d[i] + 1);
    }
  }
  for (int m = 0; m < 256; m++) {
    int c[25];
    fill(c, c + 25, 99);
    for (int i = 1; i < f.g.size(); i++) {
      if (i < 128)
        t[i] = i - 1;
      else {
        auto [j, l, r] = f.g[i];
        if (j < 24)
          continue;
        t[i] = t[(m >> (j - 24)) & 1 ? r : l];
      }
      if (d[i] < 25)
        c[d[i]] = min(c[d[i]], t[i]);
    }
    cout << m;
    for (int i = 1; i <= 14; i++) {
      c[i] = min(c[i], c[i - 1]);
      if (i >= 8)
        cout << " " << c[i];
    }
    cout << endl;
  }
}
