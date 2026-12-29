#include "solver.h"
using Wide = unsigned long long __attribute__((vector_size(64)));
using LL64 = unsigned long long;
int K, lim, minh, maxh, bit;
vector<U> localIdx;
struct Scan : Solver {
  using Solver::Solver;
  vector<Wide> present;
  vector<N> line;
  U site[32];
  int id[32];
  vector<LL> values;
  U trace(U q) {
    if (ts[q] == stamp)
      return val[q];
    ts[q] = stamp;
    auto [op, a, b] = G[q];
    if (op) {
      if (op == 2) {
        if (!((present[a][bit / 64] >> (bit % 64)) & 1))
          return val[q] = trace(b);
        if (!((present[b][bit / 64] >> (bit % 64)) & 1))
          return val[q] = trace(a);
      }
      a = trace(a);
      b = trace(b);
    } else {
      a = id[__builtin_ctz(a)];
      b = id[__builtin_ctz(b)];
    }
    line.push_back({op, a, b});
    return val[q] = line.size() - 1;
  }
  struct Batch {
    array<Wide, 13 * 13> edges;
    array<pair<U, U>, 512> lbl;
    int n;
  };
  vector<Batch> sets;
  void prep() {
    int step = 0;
    for (int h = minh; h <= maxh; ++h) {
      for (int d = 0; d <= min(lim - h, K == 12 && h == 2 ? 1 : 99); d++) {
        for (int a = 1; a < (1 << K); a++)
          if (__builtin_popcount(a) == h) {
            int x = (1 << K) - 1 - a;
            for (int b = x;; b = (b - 1) & x) {
              if (__builtin_popcount(b) == d) {
                if (!step)
                  sets.push_back({});
                Batch &t = sets.back();
                t.lbl[step] = {a, d};
                t.n = step + 1;
                for (int i = 0; i < K; i++)
                  for (int j = i + 1; j < K; j++)
                    if (((a >> i ^ a >> j) & 1) == 0 || (b >> i & 1) ||
                        (b >> j & 1))
                      t.edges[i * 13 + j][step / 64] |= 1ull << (step % 64);
                step = (step + 1) % 512;
              }
              if (!b)
                break;
            }
          }
      }
    }
    cerr << sets.size() << " batches" << endl;
  }
  vector<Wide> vv;
  void solve(U s) {
    int k = 0;
    for (U t = s; t; t &= t - 1) {
      int j = __builtin_ctz(t);
      site[k] = 1u << j;
      id[j] = k++;
    }
    ++stamp;
    line.clear();
    trace(G.size() - 1);
    vv.resize(line.size());
    static int hit[8192];
    static int tick = 0;
    ++tick;
    for (auto &t : sets) {
      for (int i = 0; i < (int)line.size(); i++) {
        auto [op, a, b] = line[i];
        vv[i] = op == 1   ? vv[a] & vv[b]
                : op == 2 ? vv[a] | vv[b]
                          : t.edges[a * 13 + b];
      }
      for (int j = 0; j < 8; j++)
        for (LL w = vv.back()[j]; w; w &= w - 1) {
          auto [h, d] = t.lbl[j * 64 + __builtin_ctzll(w)];
          if (hit[h] == tick)
            continue;
          hit[h] = tick;
          U mask = 0;
          for (U m = h; m; m &= m - 1)
            mask |= site[__builtin_ctz(m)];
          cout << s << " " << mask << " " << d << "\n";
        }
    }
  }
  void run(vector<U> &W) {
    prep();
    present.resize(G.size());
    for (int p = 0; p < (int)W.size(); p += 512) {
      Wide m[32] = {};
      int n = min<int>(512, W.size() - p);
      for (int j = 0; j < n; j++)
        for (U s = W[p + j]; s; s &= s - 1)
          m[__builtin_ctz(s)][j / 64] |= 1ull << (j % 64);
      for (int i = 2; i < (int)G.size(); i++) {
        auto [op, a, b] = G[i];
        present[i] = op == 1   ? present[a] & present[b]
                     : op == 2 ? present[a] | present[b]
                               : m[__builtin_ctz(a)] & m[__builtin_ctz(b)];
      }
      for (bit = 0; bit < n; ++bit)
        if ((present.back()[bit / 64] >> (bit % 64)) & 1)
          solve(W[p + bit]);
      if (p % 8192 == 0)
        cerr << p << "/" << W.size() << " time " << clock() / 1e6 << endl;
    }
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  K = atoi(argv[1]);
  lim = atoi(argv[2]);
  minh = atoi(argv[3]);
  maxh = atoi(argv[4]);
  U x;
  vector<U> W;

  assert(argc == 7 && 10 <= K && K <= 12);
  while (cin >> x) {
    assert(__builtin_popcount(x) == K);
    W.push_back(x);
  }
  assert(!W.empty());
  sort(W.begin(), W.end());
  W.erase(unique(W.begin(), W.end()), W.end());
  Scan g("raw", atoi(argv[6]));
  g.run(W);
}