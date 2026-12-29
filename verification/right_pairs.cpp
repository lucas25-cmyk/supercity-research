#include "right_rows.h"
int main(int argc, char **argv) {
  int k = 10;
  auto X = read(10), Y = read(k);
  Diagram D("z14");
  long z[16][10] = {};
  for (auto &y : Y)
    for (auto &x : X) {
      if (k == 10 && x.v >= y.v)
        continue;
      U h = x.v & y.v;
      if (!h)
        continue;
      int t = pc(h);
      auto &cnt = z[t];
      cnt[0]++;
      U n = h;
      bool ok = true;
      for (U s = h; s; s &= s - 1) {
        int j = __builtin_ctz(s);
        if (x.E[j] & y.E[j]) {
          ok = false;
          break;
        }
        n |= x.E[j] | y.E[j];
      }
      if (!ok)
        continue;
      cnt[1]++;
      int a = max(10, 10 + k - t - 13);
      int b = min(12, 22 - pc(n));
      if (a > b)
        continue;
      cnt[2]++;
      U f = ~(x.v | y.v);
      if (pc(f) <= 14 && !D.check(f))
        continue;
      cnt[3]++;
      if (pc(f & ((1u << 25) - 1)) < (b == 10 ? 10 : b == 11 ? 9 : 6))
        continue;
      cnt[4]++;
      if (k == 10)
        cout << x.v << " " << y.v << " " << n << " " << a << " " << b << "\n";
    }
  for (int i = 1; i <= k; i++) {
    cerr << i;
    for (auto c : z[i])
      cerr << " " << c;
    cerr << endl;
  }
}
