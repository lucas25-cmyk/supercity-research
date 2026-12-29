#define main oldmain
#include "down.cpp"
#undef main
using Row = array<U, 32>;
long long nodes;
struct Tree {
  vector<N> g;
  vector<int> c;
  Row taken{}, forbidden{};
  void init(Engine &E, U x, U y, U z) {
    vector<U> a(E.G.size());
    a[1] = 1;
    g.clear();
    g.resize(2);
    for (int i = 2; i < E.G.size(); i++) {
      auto [op, b, c] = E.G[i];
      if (!op) {
        U p = 1u << b, q = 1u << c;
        if (!(p & x) || !(q & x) || ((p & y) && (q & z)) ||
            ((p & z) && (q & y)))
          continue;
      } else {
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
      }
      a[i] = g.size();
      g.push_back({op, b, c});
    }
    assert(a.back() > 1);
    g.push_back({2, a.back(), 0});
    c.resize(g.size());
    c[0] = 1000;
    c[1] = 0;
    forbidden = {};
  }
  void take(int i) {
    if (i < 2)
      return;
    auto [op, b, d] = g[i];
    if (!op)
      taken[b] |= 1u << d;
    else if (op == 1)
      take(b), take(d);
    else
      take(c[b] <= c[d] ? b : d);
  }
  int solve() {
    for (int i = 2; i < g.size(); i++) {
      auto [op, b, d] = g[i];
      c[i] = !op       ? ((forbidden[b] >> d) & 1 ? 1000 : 1)
             : op == 1 ? min(1000, c[b] + c[d])
                       : min(c[b], c[d]);
    }
    taken = {};
    if (c.back() < 1000)
      take(g.size() - 1);
    return c.back();
  }
};
Tree t[3];
int cap;
bool go(int B) {
  nodes++;
  int s = 0;
  for (auto &a : t) {
    int w = a.solve();
    s += w;
    if (w > cap || s > B)
      return false;
  }
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < 32; k++) {
        U r = t[i].taken[k] & t[j].taken[k];
        if (!r)
          continue;
        for (int h : {i, j}) {
          t[h].forbidden[k] |= r & -r;
          if (go(B))
            return true;
          t[h].forbidden[k] ^= r & -r;
        }
        return false;
      }
  return true;
}
int main(int argc, char **argv) {
  cap = atoi(argv[1]);
  Engine e(cap, stoul(argv[2]));
  U x, y, z;
  int h = 0;
  set<U> seen;
  while (cin >> x >> y >> z) {
    if (seen.count(x | y | z))
      continue;
    t[0].init(e, x, y, z);
    t[1].init(e, y, z, x);
    t[2].init(e, z, x, y);
    int B = q(pc(x)) + q(pc(y)) + q(pc(z)) -
            q(pc(x) + pc(y) + pc(z) - pc(x | y | z));
    ++h;
    if (go(B)) {
      cerr << "found " << x << " " << y << " " << z << " at " << h << endl;
      cout << "[";
      for (auto &a : t) {
        bool first = 1;
        cout << "[";
        for (int i = 0; i < 32; i++)
          for (int j = 0; j < 32; j++)
            if ((a.taken[i] >> j) & 1) {
              if (!first)
                cout << ",";
              first = 0;
              cout << "[" << 81 + i << "," << 81 + j << "]";
            }
        cout << "],";
      }
      cout << "[";
      bool first = 1;
      for (int i = 0; i < 32; i++)
        for (int j = i + 1; j < 32; j++)
          if (!((x | y | z) >> i & 1) && !((x | y | z) >> j & 1)) {
            if (!first)
              cout << ",";
            first = 0;
            cout << "[" << 81 + i << "," << 81 + j << "]";
          }
      cout << "]]" << endl;
      seen.insert(x | y | z);
      continue;
    }
    if (h % 50 == 0)
      cerr << h << " " << nodes << " " << clock() / 1e6 << endl;
  }
  cerr << "tried " << h << " " << nodes << endl;
}
