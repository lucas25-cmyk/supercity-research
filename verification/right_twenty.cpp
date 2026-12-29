#include "adds.h"
int main() {
  Diagram D("z14");
  Add c("che13");
  vector<U> X, Z;
  for (U z : D.generate(12)) {
    if (c.cost(z) == 24)
      X.push_back(z);
    if (!(z & 4) && c.cost(z) == 30)
      Z.push_back(z);
  }
  assert(X.size() == 15885 && Z.size() == 3932);
  cerr << X.size() << " " << Z.size() << endl;
  long cnt = 0, p = 0, g = 0;
  for (U x : X)
    for (U z : Z) {
      int h = __builtin_popcount(x & z);
      if (h < 4 || h > 6)
        continue;
      U f = ~(x | z);
      if (!D.check(f))
        continue;
      cnt++;
      auto rec = [&](auto &&go, int i, U s, int k) -> void {
        if (!k) {
          U a = f ^ s;
          if (!D.check(a))
            return;
          ++p;
          // Y includes all s outside x,z, no x&z. Must take 16-h further sites
          // among the 24-2h single sites.
          U t = x ^ z;
          auto rest = [&](auto &&self, U avail, U b, int d) -> void {
            if (!d) {
              U y = s | (t ^ b);
              if (__builtin_popcount(x & b) > 2 ||
                  __builtin_popcount(z & b) > 3 || c.cost(y) != 24 || x >= y)
                return;
              g++;
              cout << x << " " << y << " " << z << "\n";
              return;
            }
            while (avail) {
              U e = avail & -avail;
              avail -= e;
              self(self, avail, b | e, d - 1);
            }
          };
          rest(rest, t, 0, 8 - h);
          return;
        }
        for (int j = i; j < 32; j++)
          if (f >> j & 1)
            go(go, j + 1, s | (1u << j), k - 1);
      };
      rec(rec, 0, 0, h - 4);
    }
  assert(cnt == 3436078 && p == 2304472 && g == 0);
  cerr << cnt << " " << p << " " << g << endl;
}
