#include "lists.h"
int main() {
  Diagram g("z14");
  auto A = g.generate(10);
  for (int k : {10, 11, 12}) {
    auto B = g.generate(k);
    long cnt = 0;
    ofstream f("s" + to_string(k));
    for (U b : B) {
      // Only the a=10 run needs b=12, so a disjoint ten-set must exist there.
      if (k == 12 &&
          none_of(A.begin(), A.end(), [&](U a) { return (a & b) == 0; }))
        continue;
      f << b << "\n";
      ++cnt;
    }
    assert(f);
    cout << k << " " << B.size() << " " << cnt << endl;
  }
}