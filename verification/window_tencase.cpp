#include "window_rows.h"
// Union of 22. One triangle graph on 10. All cores have at least 9.
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  auto T = read(10);
  Add G("g46"), D("w24");
  long pairs = 0, split = 0, trials = 0, money = 0, taken = 0;
  for (auto &x : T)
    if (!(x.v >> 24))
      assert(x.c >= 34);
  for (auto &x : T)
    if (x.v >> 24 == 1 && x.c <= 29) {
      assert(x.v & 4);
      U a = x.v & 0x7fffff;
      assert(pc(a) == 8);
      for (auto &z : T)
        if (!(z.v & x.v)) {
          U c = ~(x.v | z.v) & 0xffffff;
          assert(pc(c) == 5);
          pairs++;
          for (U b = a; b; b = (b - 1) & a) {
            if (pc(b) != 4 || !(b & 4))
              continue;
            U d = a ^ b;
            bool ok = true;
            for (U p = b; p; p &= p - 1)
              if (x.E[__builtin_ctz(p)] & d)
                ok = false;
            if (!ok)
              continue;
            split++;
            int g[128], h[128], e[128], f[128];
            for (int i = 0; i < 128; i++) {
              U t = (U)i << 25;
              g[i] = min(G.cost(b | c | t), 47);
              h[i] = min(G.cost(d | c | t), 47);
              e[i] = pc(i) <= 5 ? min(D.cost(b | c | t), 63) : g[i];
              f[i] = pc(i) <= 5 ? min(D.cost(d | c | t), 63) : h[i];
            }
            for (int i = 1; i < 128; i++) {
              if (pc(i) < 2)
                continue;
              for (int j = i;; j = (j - 1) & i) {
                int k = (127 ^ i) | j;
                int s = pc(i), t = pc(k);
                if (t >= 2) {
                  ++trials;
                  int B = 107 + 2 * (s + t - 2) - (s - 1) * (t - 1);
                  int By = (9 + s) * (8 + s) / 2 - 4 * (5 + pc(j));
                  int Bz = (9 + t) * (8 + t) / 2 - 4 * (5 + pc(j));
                  // At most nine edges of x lie outside K.
                  if (g[i] <= By && h[k] <= Bz && g[i] + h[k] + x.c <= B) {
                    money++;
                    int core = 3 * 36 - 13 * 12 / 2;
                    if (e[i] + f[k] + 2 * x.c - 9 <= B + core) {
                      U Y = b | c | (U(i) << 25), Z = d | c | (U(k) << 25);
                      if (By - g[i] < Bz - h[k])
                        swap(Y, Z);
                      cout << Z << " " << Y << " " << x.v << "\n";
                      ++taken;
                    }
                  }
                }
                if (!j)
                  break;
              }
            }
          }
        }
    }
  cerr << pairs << " " << split << " " << trials << " " << money << " " << taken
       << endl;
}
