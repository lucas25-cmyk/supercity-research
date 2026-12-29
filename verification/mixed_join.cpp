#include "lists.h"
int main(int argc, char **argv) {
  int a = atoi(argv[1]), b = atoi(argv[2]);
  Diagram D("z14");
  auto A = D.generate(a);
  cerr << "A " << A.size() << endl;
  struct Opt {
    U H;
    int lim;
  };
  map<U, vector<Opt>> B;
  ifstream f("p" + to_string(b));
  U x, h;
  int d, ct = 0;
  while (f >> x >> h >> d) {
    int lim = 15 - a - __builtin_popcount(h) - d;
    if (lim < 0)
      continue;
    B[x].push_back({h, lim});
    ct++;
  }
  cerr << "B " << B.size() << " H " << ct << endl;
  vector<array<U, 4>> T;
  long pairs = 0, triples = 0;
  for (auto &[bmask, opts] : B) {
    for (U amask : A)
      if (!(amask & bmask)) {
        ++pairs;
        auto c0 = ~(amask | bmask);
        if (D.check(c0))
          abort();
        for (auto [h, r] : opts) {
          auto c = c0 | h;
          triples++;
          if (__builtin_popcount(c) <= 14 && !D.check(c))
            continue;
          T.push_back({c, h, U(r), amask});
        }
      }
  }
  cerr << "pairs " << pairs << " pre " << triples << " post " << T.size()
       << endl;
  sort(T.begin(), T.end());
  U lasth = 0, lastc = 0;
  long groups = 0, uni = 0;
  for (auto [c, h, r, amask] : T) {
    if (c != lastc)
      ++groups;
    if (c != lastc || h != lasth)
      uni++;
    lastc = c;
    lasth = h;
  }
  cerr << groups << " " << uni << endl;
  cout.write((char *)T.data(), T.size() * sizeof(T[0]));
}
