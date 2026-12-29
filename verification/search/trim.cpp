#include "solver.h"
using Wide = uint64_t __attribute__((vector_size(64)));
using Record = array<U, 3>;
int pc(U x) { return __builtin_popcount(x); }
int q(int i) { return i * (i - 1) / 2; }
struct Engine {
  vector<N> G;
  vector<Wide> m;
  Engine(int cap, U allow) {
    Solver s("raw", cap, allow);
    vector<U> a(s.G.size());
    a[1] = 1;
    G.resize(2);
    unordered_map<LL, U> M;
    for (int i = 2; i < s.G.size(); i++) {
      auto [op, b, c] = s.G[i];
      if (!op) {
        a[i] = G.size();
        G.push_back({0, U(__builtin_ctz(b)), U(__builtin_ctz(c))});
        continue;
      }
      b = a[b];
      c = a[c];
      if (b > c)
        swap(b, c);
      if (b == c) {
        a[i] = b;
        continue;
      }
      if (b <= 1) {
        a[i] = op == 1 ? b ? c : 0 : b ? 1 : c;
        continue;
      }
      LL id = (LL(op) << 62) | (LL(b) << 31) | c;
      U &x = M[id];
      if (!x) {
        x = G.size();
        G.push_back({op, b, c});
      }
      a[i] = x;
    }
    U rt = a.back();
    a.assign(G.size(), 0);
    a[rt] = 1;
    for (int i = G.size() - 1; i >= 2; i--)
      if (a[i] && G[i].t)
        a[G[i].a] = a[G[i].b] = 1;
    int sz = 2;
    for (int i = 2; i < G.size(); i++)
      if (a[i]) {
        auto [op, b, c] = G[i];
        if (op)
          b = a[b], c = a[c];
        a[i] = sz;
        G[sz++] = {op, b, c};
      }
    assert(a[rt] == sz - 1);
    G.resize(sz);
    m.resize(sz);
    m[1] = ~Wide{};
    cerr << "nodes " << sz << endl;
  }
  vector<Record> step(vector<Record> &V, int t) {
    vector<Record> ans;
    for (int h = 0; h < V.size(); h += 512) {
      int k = min<int>(512, V.size() - h);
      Wide E[32][32] = {};
      for (int j = 0; j < k; j++) {
        auto r = V[h + j];
        U x = r[t], y = r[(t + 1) % 3], z = r[(t + 2) % 3];
        for (U p = x; p; p &= p - 1) {
          U v = p & -p;
          for (U l = (p ^ v) & ~((v & y ? z : 0) | (v & z ? y : 0)); l;
               l &= l - 1)
            E[__builtin_ctz(p)][__builtin_ctz(l)][j / 64] |= 1ull << (j % 64);
        }
      }
      for (int i = 2; i < G.size(); i++) {
        auto [o, b, c] = G[i];
        m[i] = o == 1 ? m[b] & m[c] : o == 2 ? m[b] | m[c] : E[b][c];
      }
      auto a = m.back();
      for (int j = 0; j < k; j++)
        if ((a[j / 64] >> (j % 64)) & 1)
          ans.push_back(V[h + j]);
    }
    cerr << t << " " << V.size() << " -> " << ans.size() << " time "
         << clock() / 1e6 << endl;
    return ans;
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int cap = atoi(argv[1]);
  U allow = argc > 2 ? stoul(argv[2]) : ~0u;
  Engine E(cap, allow);
  vector<Record> V;
  Record r;
  while (cin >> r[0] >> r[1] >> r[2]) {
    assert(!((r[0] | r[1] | r[2]) & ~allow) && !(r[0] & r[1] & r[2]));
    V.push_back(r);
    if (V.size() == 1000000) {
      for (int t : {1, 0, 2})
        V = E.step(V, t);
      for (auto a : V)
        cout << a[0] << " " << a[1] << " " << a[2] << "\n";
      V.clear();
    }
  }
  assert(cin.eof());
  for (int t : {1, 0, 2})
    V = E.step(V, t);
  for (auto a : V)
    cout << a[0] << " " << a[1] << " " << a[2] << "\n";
}
