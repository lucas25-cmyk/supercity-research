#include "adds.h"
using Wide = uint64_t __attribute__((vector_size(64)));
using Triple = array<U, 3>;
int pc(U v) { return __builtin_popcount(v); }
int q(int a) { return a * (a - 1) / 2; }
int cap(Triple &t, Add &f, int k) {
  int m[3], d[3], u[3], z[3];
  int sum = 0, size = 0;
  for (int i = 0; i < 3; i++) {
    m[i] = min(f.cost(t[i]), 47);
    z[i] = pc(t[i]);
    size += z[i];
    sum += q(z[i]);
    d[i] = pc(t[(i + 1) % 3] & t[(i + 2) % 3]);
  }
  sum -= q(size - 22);
  for (int i = 0; i < 3; i++)
    u[i] = q(z[i]) - d[(i + 1) % 3] * d[(i + 2) % 3];
  int best = 100, b = 0;
  for (int i = 0; i < 2; i++) {
    int j = (i + 1) % 3, l = (i + 2) % 3;
    int mx = min({sum - m[j] - m[l], u[i], u[i] + u[j] - q(d[l]) - m[j],
                  u[i] + u[l] - q(d[j]) - m[l]});
    if (mx < best)
      best = mx, b = i;
  }
  if (k < 0)
    swap(t[0], t[b]);
  return best;
}

// The first two colors meet a third on ten sites with 104 and 105 private.
constexpr U allowed = 0xfe7fffffu;
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  Add f("g46");
  map<int, vector<Triple>> sets;
  Triple t;
  long n = 0;
  while (cin >> t[0] >> t[1] >> t[2]) {
    U u = t[0] | t[1] | t[2];
    assert(pc(u) == 22 && pc(u & 0xffffff) == 14 &&
           !((t[0] | t[1]) & ~allowed) && pc(t[2]) == 10);
    assert(!(t[0] & t[1] & t[2]));
    int b = cap(t, f, -1);
    assert(b <= 65);
    int limit = b <= 33   ? 33
                : b <= 36 ? 36
                : b <= 41 ? 41
                : b <= 46 ? 46
                : b <= 52 ? 52
                          : 65;
    sets[limit].push_back(t);
    ++n;
  }
  assert(cin.eof());
  cerr << "records " << n << endl;
  vector<Triple> all;
  for (auto &[limit, W] : sets) {
    Solver s("raw", limit, allowed);
    auto &G = s.G;
    vector<Wide> m(G.size());
    int t = 0;
    vector<array<U, 3>> V;
    for (int i = 0; i < W.size(); i += 512) {
      Wide a[32][32] = {};
      int n = min<int>(512, W.size() - i);
      for (int j = 0; j < n; j++) {
        auto w = W[i + j];
        U x = w[t], y = w[(t + 1) % 3], z = w[(t + 2) % 3];
        for (U l = x; l; l &= l - 1) {
          U b = l & -l;
          for (U r = (l ^ b) & ~((b & y ? z : 0) | (b & z ? y : 0)); r;
               r &= r - 1)
            a[__builtin_ctz(l)][__builtin_ctz(r)][j / 64] |= 1ull << (j % 64);
        }
      }
      for (int j = 2; j < G.size(); j++) {
        auto [o, b, c] = G[j];
        m[j] = o == 1   ? m[b] & m[c]
               : o == 2 ? m[b] | m[c]
                        : a[__builtin_ctz(b)][__builtin_ctz(c)];
      }
      for (int j = 0; j < n; j++)
        if (m.back()[j / 64] >> (j % 64) & 1)
          V.push_back(W[i + j]);
    }

    cerr << limit << " " << W.size() << " " << V.size() << " " << clock() / 1e6
         << endl;
    all.insert(all.end(), V.begin(), V.end());
  }
  vector<Triple> W;
  W.swap(all);
  if (W.empty())
    return 0;
  Solver s("raw", 65, allowed);
  auto &G = s.G;
  vector<Wide> m(G.size());
  for (int t = 1; t < 2; t++) {
    vector<array<U, 3>> V;
    for (int i = 0; i < W.size(); i += 512) {
      Wide a[32][32] = {};
      int n = min<int>(512, W.size() - i);
      for (int j = 0; j < n; j++) {
        auto w = W[i + j];
        U x = w[t], y = w[(t + 1) % 3], z = w[(t + 2) % 3];
        for (U l = x; l; l &= l - 1) {
          U b = l & -l;
          for (U r = (l ^ b) & ~((b & y ? z : 0) | (b & z ? y : 0)); r;
               r &= r - 1)
            a[__builtin_ctz(l)][__builtin_ctz(r)][j / 64] |= 1ull << (j % 64);
        }
      }
      for (int j = 2; j < G.size(); j++) {
        auto [o, b, c] = G[j];
        m[j] = o == 1   ? m[b] & m[c]
               : o == 2 ? m[b] | m[c]
                        : a[__builtin_ctz(b)][__builtin_ctz(c)];
      }
      for (int j = 0; j < n; j++)
        if (m.back()[j / 64] >> (j % 64) & 1)
          V.push_back(W[i + j]);
    }
    W.swap(V);
    cerr << t << " " << W.size() << " " << clock() / 1e6 << endl;
  }
  for (auto [x, y, z] : W)
    cout << x << " " << y << " " << z << "\n";
}
