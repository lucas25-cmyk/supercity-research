#include "right_rows.h"
int main() {
  auto V = read(10);
  map<U, Row *> M;
  for (auto &u : V)
    M[u.v] = &u;
  Diagram D("z14");
  Add c("che14");
  U a, x, y, z;
  long n = 0, k = 0;
  while (cin >> a >> x >> y >> z) {
    auto &u = *M[x], &v = *M[y];
    for (U r = z; r; r = (r - 1) & z)
      if (pc(r) >= 10 && (r & x) && (r & y)) {
        int d = 12 - pc(a), q = 90 + d * pc(r) - d * (d + 1) / 2;
        if (pc(r) <= 14 && c.cost(r) > q - u.c - v.c)
          continue;
        int p = pc(r) <= 14 ? c.cost(r) : 24;
        ++n;
        int i = u.c, j = v.c;
        if (i + j + p > q)
          continue;
        ++k;
        cout << a << " " << x << " " << y << " " << r << " " << q << " " << i
             << " " << j << " " << p << "\n";
      }
  }
  cerr << n << " " << k << endl;
}
