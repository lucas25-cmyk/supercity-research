#include "adds.h"
int pc(U i) { return __builtin_popcount(i); }
int main() {
  Diagram D("z14");
  Add f("g46");
  for (int c = 15; c <= 19; c++) {
    ifstream masks("U" + to_string(c));
    int i;
    set<int> a;
    string s;
    while (getline(masks, s)) {
      stringstream k(s);
      k >> i;
      a.insert(i);
    }
    int n = 0;
    map<int, int> m;
    for (int t : a) {
      U z = 1u << (24 - c), p = z - 1;
      while (p < (1u << 24)) {
        U key = p | (U(t) << 24);
        U v = ~key;
        if ((v & 4) && (v & 3) && D.check(key)) {
          int low = f.cost(v), alt = f.cost(v & ~4);
          if (2 * low + alt <= 89) {
            bool ok = true;
            for (U h = v; h && ok; h &= h - 1)
              if (2 * low + f.cost(v ^ (h & -h)) > 89)
                ok = false;
            if (ok) {
              cout << c << " " << key << " " << low << " " << alt << "\n";
              m[t]++;
              n++;
            }
          }
        }
        U u = p & -p, H = p + u;
        p = H | (((H ^ p) / u) >> 2);
      }
    }
    cerr << c << " " << n << " ";
    for (auto [t, h] : m)
      cerr << t << ":" << h << " ";
    cerr << endl;
  }
}
