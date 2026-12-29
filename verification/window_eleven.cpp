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

  vector<int> cost;
  int minval(U avoid) {
    cost.resize(line.size());
    for (int i = 0; i < (int)line.size(); i++) {
      auto [op, a, b] = line[i];
      cost[i] = op == 1   ? min(1000, cost[a] + cost[b])
                : op == 2 ? min(cost[a], cost[b])
                          : ((site[a] | site[b]) == avoid ? 1000 : 1);
    }
    return cost.back();
  }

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
    int c = minval(0);

    vector<U> e;
    function<void(U)> go = [&](U i) {
      auto [op, a, b] = line[i];
      if (!op) {
        e.push_back(site[a] | site[b]);
        return;
      }
      if (op == 1) {
        go(a);
        go(b);
      } else
        go(cost[a] < cost[b] ? a : b);
    };
    go(line.size() - 1);
    cout << s << " " << c;
    for (U w : e) {
      int p = minval(w);
      if (p > c)
        cout << " " << w << " " << p;
    }
    cout << "\n";
  }
  void run(vector<U> &W) {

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

  ifstream file("s11");
  while (file >> x) {
    assert(__builtin_popcount(x) == 11);
    W.push_back(x);
  }
  assert(W.size() == 504721 && K == 11);
  Scan g("raw", 55);
  g.run(W);
}
