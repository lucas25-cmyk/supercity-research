#include "adds.h"
int pc(U x) { return __builtin_popcount(x); }
struct Row {
  U v;
  int c;
  U E[32] = {};
  vector<U> edges;
};
vector<Row> read(int k) {
  ifstream f("edges" + to_string(k));
  vector<Row> r;
  string l;
  while (getline(f, l)) {
    stringstream s(l);
    Row w;
    s >> w.v >> w.c;
    U e;
    int p;
    while (s >> e >> p)
      if (p >= 1000) {
        w.edges.push_back(e);
        U a = e & -e, b = e ^ a;
        w.E[__builtin_ctz(a)] |= b;
        w.E[__builtin_ctz(b)] |= a;
      }
    r.push_back(w);
  }
  assert(r.size() == (k==10 ? 9579 : 504721));
  return r;
}
