// p is private, d is the opposite pair-shared part.
// b[h] is the number of available edges for colour mask h.
#include <bits/stdc++.h>
using namespace std;
int q(int i) { return i * (i - 1) / 2; }
struct Type {
  int p[3], d[3], s[3], b[8]; // d[i] opposite i
  Type(int x1, int x2, int x3, int d1, int d2, int d3)
      : p{x1, x2, x3}, d{d1, d2, d3} {
    for (int i = 0; i < 3; i++)
      s[i] = p[i] + d[(i + 1) % 3] + d[(i + 2) % 3];
    for (int h = 0; h < 8; h++) {
      b[h] = 0;
      for (int i = 0; i < 3; i++) {
        if (h >> i & 1)
          b[h] += q(s[i]) - d[(i + 1) % 3] * d[(i + 2) % 3];
        if ((h | (1 << i)) == 7)
          b[h] -= q(d[i]);
      }
    }
  }
};
vector<Type> group[23];
void fillgroups() {
  for (int i = 0; i <= 22; i++)
    for (int j = 0; j + i <= 22; j++)
      for (int k = 0; k + i + j <= 22; k++)
        for (int a = 0; a + k + i + j <= 22; a++)
          for (int b = 0; b + a + k + i + j <= 22; b++)
            for (int c = 0; c + b + a + k + i + j <= 22; c++)
              group[i + j + k + a + b + c].emplace_back(i, j, k, a, b, c);
}

int m[2][256][16], w[2][256][16];
int pc(int i) { return __builtin_popcount(i); }
int main(int argc, char **argv) {
  int u = atoi(argv[1]), C = atoi(argv[2]);
  assert((u == 20 && C >= 14 && C <= 19) || ((u == 21 || u == 22) && (C == 14 || C == 15)));
  fillgroups();
  for (int h = 0; h < 2; h++) {
    bool no104 = u==22 && C==15 && h;
    ifstream g(no104?"Bg46":h ? "Qg46" : "Rg46"), k(no104?"Bw24":h ? "Qw24" : "Rw24");
    for (int i = 0; i < 256; i++) {
      int v;
      g >> v;
      k >> v;
      for (int j = 8; j <= 14; j++) {
        g >> m[h][i][j];
        k >> w[h][i][j];
      }
    }
  }
  map<array<int, 4>, set<int>> L;
  map<int, int> M;
  auto &P = group[C];
  P.erase(remove_if(P.begin(), P.end(),
                    [](Type &u) { return min({u.s[0], u.s[1], u.s[2]}) < 9; }),
          P.end());
  for (int A = 0; A < 256; A++)
    if (pc(A) == 8 - u + C) {
      if (u == 22 && A>1) continue;
      int V = 255 ^ A;
      for (int a = 0; a <= V; a++)
        if (!(a & ~V))
          for (int b = 0; b <= V; b++)
            if (!(b & ~V)) {
              if (pc(a) > pc(b) || (pc(a) == pc(b) && a > b))
                continue;
              int free = (a ^ b), need = V & ~(a | b);
              for (int c = free;; c = (c - 1) & free) {
                int z = c | need;
                int t[3] = {a, b, z};
                if (pc(z) >= pc(b) && (pc(z) > pc(b) || z >= b))
                  for (auto &j : group[C]) {
                    auto &x = j.s;
                    if (min({x[0], x[1], x[2]}) < 9)
                      continue;
                    if (min({x[0] + pc(a), x[1] + pc(b), x[2] + pc(z)}) < 10)
                      continue;
                    Type f(j.p[0] + pc(a & ~(b | z)), j.p[1] + pc(b & ~(a | z)),
                           j.p[2] + pc(z & ~(a | b)), j.d[0] + pc(b & z),
                           j.d[1] + pc(a & z), j.d[2] + pc(a & b));
                    if (!f.d[0] || !f.d[1] || !f.d[2] || f.b[7] < 78)
                      continue;
                    if ((f.s[0] == 10) + (f.s[1] == 10) + (f.s[2] == 10) > 1)
                      continue;
                    for (int h = 1; h <= 7; h++) {
                      if (u >= 21 && h != 7)
                        continue;
                      int e[3], l[3];
                      bool ok = 1;
                      for (int i = 0; i < 3; i++) {
                        int v = (h >> i) & 1, p = t[i], d = x[i];
                        e[i] = d <= 14 ? min(47, m[v][p][d]) : (v ? 30 : 24);
                        l[i] = d + pc(p) <= 14 ? min(63, w[v][p][d]) : e[i];
                        if (d == 9 && pc(p) == 1 && (!j.p[i] || f.p[i] < 2))
                          ok = false;
                        // A tail attached to the entire core cannot belong
                        // to one partner if the other meets this core.
                        if (d == 9 && pc(p) == 2 && p != 3) {
                          int attached = p & 1 ? 1 : p;
                          for (int l = 0; l < 3; ++l)
                            if (l != i && (t[l] & attached) && j.d[l])
                              ok = false;
                        }
                      }
                      for (int k = 1; k < 8; k++) {
                        int me = 0, ml = 0;
                        for (int i = 0; i < 3; i++)
                          if (k >> i & 1) {
                            me += e[i];
                            ml += max(l[i],
                                      2 * e[i] - (f.b[1 << i] - j.b[1 << i]));
                          }
                        if (me > f.b[k] || ml > f.b[k] + j.b[k])
                          ok = false;
                      }
                      // Restricted to core plus a selection of tails,
                      // forbidding pairs across groups.
                      int common = V;
                      for (int d = common; d && ok; d = (d - 1) & common) {
                        Type R(j.p[0] + pc(d & a & ~(b | z)),
                               j.p[1] + pc(d & b & ~(a | z)),
                               j.p[2] + pc(d & z & ~(a | b)),
                               j.d[0] + pc(b & z & d), j.d[1] + pc(a & z & d),
                               j.d[2] + pc(a & b & d));
                        for (int k = 1; k < 8; k++) {
                          for (int r = k; r; r = (r - 1) & k) {
                            int price = 0, base = 0;
                            for (int i = 0; i < 3; i++)
                              if (k >> i & 1) {
                                price += (r >> i & 1) ? 2 * e[i] : l[i];
                                if (r >> i & 1)
                                  base += e[i];
                              }
                            if (price - (f.b[r] - R.b[r]) > f.b[k] + R.b[k] ||
                                base - (f.b[r] - R.b[r]) > R.b[k])
                              ok = false;
                          }
                          int ml = 0, mm = 0;
                          for (int i = 0; i < 3; i++)
                            if (k >> i & 1) {
                              int outside = f.b[1 << i] - R.b[1 << i];
                              ml += max(l[i], 2 * e[i] - outside);
                              mm += max(0, e[i] - outside);
                            }
                          if (ml > f.b[k] + R.b[k] || mm > R.b[k])
                            ok = false;
                        }
                      }
                      if (!ok)
                        continue;
                      if (u == 20 && h == 7)
                        continue;
                      assert(j.p[0] <= 9 && j.p[1] <= 9);
                      L[{a, b, z, h}].insert(x[0] * 1000000 + x[1] * 10000 +
                                             x[2] * 100 + j.p[0] * 10 + j.p[1]);
                      M[A]++;
                    }
                  }
                if (!c)
                  break;
              }
            }
    }
  for (auto [X, V] : L) {
    auto [a, b, z, h] = X;
    cout << (255 ^ (a | b | z)) << " " << a << " " << b << " " << z << " " << h
         << " ";
    for (int i : V)
      cout << i << " ";
    cout << endl;
  }
  for (auto [x, n] : M)
    cerr << x << ":" << n << " ";
  cerr << endl;
}
