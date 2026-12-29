#include "window_rows.h"
#include <immintrin.h>
// u=21, c=15. If a triangle member has size ten, it contains
// 83,104,105. The other two members avoid 104 and 105.
constexpr U K = 0xffffff;
int q(int n) { return n * (n - 1) / 2; }
Add f("g46"), g("w24");
unsigned char cacheMax[2][1 << 23];
int lo(U v) { return min(f.cost(v), 47); }
int lower(U m) {
  auto &x = cacheMax[!!(m & (1 << 25))][m & 0x7fffff];
  assert((m >> 24) == 248 || (m >> 24) == 242);
  if (!x)
    x = lo(m);
  return x;
}
long n0 = 0, n1 = 0, n2 = 0, n3 = 0, n4 = 0, n5 = 0;
struct Part {
  U s;
  int a, e, h;
};
vector<Part> P[32];
void grow(U x, int price, U b, U d, U y, U z, U tail) {
  int l = pc(y), r = pc(z);
  int a = lower(y | tail), t = lower(z | tail);
  if (price + a + t > 100)
    return;
  n3++;
  int cut = 100 - price;
  int capCore = 36 + q(l) + q(r) - q(l + r + 9 - 15);
  int h = pc(y & z);
  for (int i = 0; i < 32; i++) {
    P[i].clear();
    if (l + pc(i) < 11 ||
        price + a + t + (l + pc(i) - 11) * max(0, r - 11) > 100)
      continue;
    U Y = y | _pdep_u32(i, tail);
    int ey = lo(Y);
    if (ey + t > cut || ey > q(pc(Y)) - pc(b) * h)
      continue;
    int wy = pc(Y) <= 14 ? min(63, g.cost(Y)) : ey;
    P[i].push_back({Y, pc(Y), ey, wy});
  }
  for (int j = 0; j < 32; j++) {
    if (r + pc(j) < 11)
      continue;
    U Z = z | _pdep_u32(j, tail);
    int ez = lo(Z);
    if (ez + a > cut || ez > q(pc(Z)) - pc(d) * h)
      continue;
    int wz = pc(Z) <= 14 ? min(63, g.cost(Z)) : ez;
    for (int v = j;; v = (v - 1) & j) {
      int i = (31 ^ j) | v;
      if (!P[i].empty()) {
        auto [Y, s, ey, wy] = P[i].front();
        int B = 100 - (s - 11) * (pc(Z) - 11);
        int w = h + pc(v);
        int p = q(s) - pc(b) * w, r0 = q(pc(Z)) - pc(d) * w;
        if (ey + ez + price <= B && ey <= p && ez <= r0 &&
            ey + ez <= p + r0 - q(w)) {
          n4++;
          if (wy + wz + 2 * price - 9 <= B + capCore) {
            n5++;
            assert((Y | Z | x) == (y | z | x | tail) && !(x & Y & Z));
            if (p - ey > r0 - ez)
              swap(Y, Z); // first is more constrained
            cout << Y << " " << Z << " " << x << "\n";
            if (p - ey > r0 - ez)
              swap(Y, Z);
          }
        }
      }
      if (!v)
        break;
    }
  }
}
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  auto t = read(10);
  vector<U> A;
  U m;
  ifstream in("s11");
  while (in >> m)
    if (!(m & 0x1800004) && pc(m >> 24) == 2)
      A.push_back(m);
  assert(A.size() == 17544);
  for (auto &x : t)
    if ((x.v & 4) && (x.v >> 24) && x.c <= 36) {
      U X = x.v & 0x7fffff;
      vector<pair<U, U>> splits;
      for (U b = X; b; b = (b - 1) & X) {
        if (pc(b) < 3 || pc(b) > 5)
          continue;
        U e = X & ~b;
        for (U j = b; j; j &= j - 1)
          e &= ~x.E[__builtin_ctz(j)];
        for (U d = e; d; d = (d - 1) & e)
          if (pc(d) >= 3 && pc(d) <= 5 && b < d && pc(d) * pc(b) + x.c <= 45)
            splits.emplace_back(b, d);
      }
      if (splits.empty())
        continue;
      for (auto a : A)
        if (!(a & x.v)) {
          n0++;
          U W = ~(a | x.v), U0 = W & K, T = W & ~K;
          assert(pc(U0) == 6 && pc(T) == 5);
          for (auto [b, d] : splits) {
            n1++;
            int p = lower(b | W);
            if (p > 100 - x.c - ((d & 4) ? 24 : 30))
              continue;
            int r = lower(d | W);
            if (p + r + x.c > 100)
              continue;
            n2++;
            for (U j = U0;; j = (j - 1) & U0) {
              if (pc(j) <= pc(b) - 3) {
                U D = U0 ^ j;
                for (U k = D;; k = (k - 1) & D) {
                  if (pc(k) <= pc(d) - 3)
                    grow(x.v, x.c, b, d, b | D, d | (U0 ^ k), T);
                  if (!k)
                    break;
                }
              }
              if (!j)
                break;
            }
          }
        }
    }
  cerr << n0 << " " << n1 << " " << n2 << " " << n3 << " " << n4 << " " << n5
       << endl;
}
