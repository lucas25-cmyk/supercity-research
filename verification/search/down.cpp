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
  vector<int> val, vis;
  using Id = unsigned __int128;
  struct Tag {
    int e;
    Id core;
  };
  vector<Id> force;
  int stamp = 0;
  vector<Tag> step(vector<Record> &V, int t) {
    val.resize(G.size());
    vis.resize(G.size());
    force.resize(G.size());
    vector<Tag> values;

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
      for (int j = 0; j < k; j++) {
        if (!((a[j / 64] >> (j % 64)) & 1)) {
          values.push_back({999, 0});
          continue;
        }
        ++stamp;
        U S = V[h + j][t];
        int z = pc(S);
        auto go = [&](auto &&self, U i) -> int {
          if (!((m[i][j / 64] >> (j % 64)) & 1))
            return 999;
          if (i <= 1)
            return 0;
          if (vis[i] == stamp)
            return val[i];
          vis[i] = stamp;
          auto [op, b, c] = G[i];
          if (!op) {
            U l = pc(S & ((1u << b) - 1)), r = pc(S & ((1u << c) - 1));
            force[i] = q(r) + l < 128 ? (Id(1) << (q(r) + l)) : 0;
            return val[i] = 1;
          }
          int d = self(self, b), e = self(self, c);
          if (op == 1) {
            force[i] = force[b] | force[c];
            return val[i] = min(d + e, 999);
          }
          force[i] = d >= 999   ? force[c]
                     : e >= 999 ? force[b]
                                : force[b] & force[c];
          return val[i] = min(d, e);
        };
        int e = go(go, G.size() - 1);
        values.push_back({e, force.back()});
        ans.push_back({});
      }
    }
    cerr << t << " " << V.size() << " -> " << ans.size() << " time "
         << clock() / 1e6 << endl;
    return values;
  }
};
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using U = uint32_t;
using LL = uint64_t;
LL tri[1 << 20];
inline LL key(U a, U b, U c) {
  b &= a;
  c &= a;
  if (b > c)
    swap(b, c);
  return LL(a) << 32 | (tri[_pext_u32(b, a)] + 2 * tri[_pext_u32(c, a)]);
}
struct H {
  size_t operator()(LL x) const {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }
};
struct Pool {
  Engine &e;
  unordered_map<LL, int, H> K;
  vector<Engine::Tag> vals;
  Pool(Engine &en) : e(en) {}
  vector<int> index(vector<Record> &V, int t) {
    vector<Record> B;
    vector<int> ids;
    ids.reserve(V.size());
    for (auto r : V) {
      LL k = key(r[t], r[(t + 1) % 3], r[(t + 2) % 3]);
      auto [j, b] = K.emplace(k, K.size());
      if (b)
        B.push_back(r);
      ids.push_back(j->second);
    }
    cerr << "pool " << K.size() << " new ";
    auto v = e.step(B, t);
    vals.insert(vals.end(), v.begin(), v.end());
    return ids;
  }
};
inline bool conflict(U X, U Y, Engine::Id a, Engine::Id b) {
  U xy = X & Y;
  for (U x = xy; x; x &= x - 1) {
    U l = x & -x;
    for (U y = x ^ l; y; y &= y - 1) {
      U r = y & -y;
      U s = pc(X & (l - 1)) + q(pc(X & (r - 1))),
        t = pc(Y & (l - 1)) + q(pc(Y & (r - 1)));
      if (s < 128 && t < 128 && (a >> s & b >> t & 1))
        return true;
    }
  }
  return false;
}
int main(int argc, char **argv) {
  for (U i = 1; i < (1 << 20); i++)
    tri[i] = 3 * tri[i >> 1] + (i & 1);
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int cap = atoi(argv[1]);
  U allow = stoul(argv[2]);
  LL lim = atoll(argv[3]);
  int batch = atoi(argv[4]);
  Engine E(cap, allow);
  Pool P(E);
  LL done = 0;
  while (done < lim) {
    vector<Record> V;
    Record r;
    V.reserve(batch);
    while (done < lim && V.size() < batch && cin.read((char *)r.data(), 12)) {
      assert(!((r[0] | r[1] | r[2]) & ~allow) && !(r[0] & r[1] & r[2]));
      for (U w : r)
        assert(pc(w) <= 20);
      V.push_back(r);
      done++;
    }
    if (V.empty())
      break;
    if (P.K.size() > 13000000) {
      P.K.clear();
      P.vals.clear();
    }
    vector<int> idx[3];
    vector<U> A(V.size());
    iota(A.begin(), A.end(), 0);
    int seen = 0;
    vector<Record> B = V;
    for (int p = 0; p < 3 && !B.empty(); p++) {
      int t = argv[5][p] - '0';
      auto J = P.index(B, t);
      idx[t].resize(V.size());
      int m = 0;
      for (int i = 0; i < B.size(); i++) {
        auto w = B[i];
        int k = A[i];
        auto v = P.vals[J[i]];
        idx[t][k] = J[i];
        if (v.e > cap)
          continue;
        int b = pc(w[0] | w[1] | w[2]), n = 0, cost = v.e;
        bool ok = 1;
        for (int j = 0; j < 3; j++) {
          b += 0;
          int s = pc(w[j]);
          n += s;
          if (j == t)
            continue;
          if (seen >> j & 1) {
            auto u = P.vals[idx[j][k]];
            cost += u.e;
            if (conflict(w[t], w[j], v.core, u.core))
              ok = 0;
          } else
            cost += ((w[j] & 4) && (w[j] & 3)) ? 24 : 30;
        }
        if (ok && cost <= q(pc(w[0])) + q(pc(w[1])) + q(pc(w[2])) - q(n - b))
          B[m] = w, A[m++] = k;
      }
      B.resize(m);
      seen |= 1 << t;
      cerr << "step " << t << " left " << m << " " << clock() / 1e6 << endl;
    }
    for (auto w : B)
      cout << w[0] << " " << w[1] << " " << w[2] << "\n";
    cerr << "batch " << done << " " << B.size() << " " << clock() / 1e6 << endl;
  }
  assert(done == lim || cin.eof());
  return 0;
}
