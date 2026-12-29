#include "window_rows.h"
int main() {
  Add J("J8"), G("g46");
  long count = 0;
  // The minimum number of core and tail selections to reach a terminal.
  auto check = [&](auto &&go, U i, U v) -> void {
    if (!i || pc(v & 0xffffff) > 8)
      return;
    if (i < 128) {
      assert(i >= 52);
      if (i == 52) {
        count++;
        assert(pc(v) >= 12);
        assert(pc(v >> 24) >= 5 || (v & (1u << 24)));
      }
      return;
    }
    auto [j, a, b] = J.g[i];
    go(go, a, v);
    go(go, b, v | (1u << j));
  };
  assert(pc(0xffffff) == 24);
  check(check, J.root, 0);
  assert(count == 13550);
  cout << "Short-core accepting paths at price 51: " << count << endl;
  auto T = read(10), U11 = read(11);
  int n = 0, s = 0, t = 0;
  for (auto &x : T) {
    if (!(x.v >> 24))
      assert(x.c >= 34);
    if (x.c == 25)
      assert(x.v >> 24 == 1);
    if (x.v >> 24) {
      n++;
      assert(x.v >> 24 == 1 && pc(x.E[23]) == 9 && pc(x.E[24]) == 9);
    }
  }
  for (auto &x : U11) {
    assert(pc(x.v >> 24) <= 2);
    if (x.c == 24)
      assert(!(x.v >> 24));
    if (pc(x.v >> 24) != 2)
      continue;
    if ((x.v >> 24) == 3)
      continue;
    if ((x.v >> 24) & 1) {
      s++;
      assert(pc(x.E[24] & 0xffffff) == 9);
    } else {
      t++;
      for (U z = x.v & ~0xffffffu; z; z &= z - 1)
        assert(pc(x.E[__builtin_ctz(z)] & 0xffffff) == 9);
    }
  }
  assert(n == 9074 && s == 54444 && t == 82145);
  for (int h = 0; h <= 1; ++h) {
    ifstream f(h ? "Qg46" : "Rg46");
    for (int i = 0; i < 256; ++i) {
      int k, p;
      assert(f >> k && k == i);
      for (int j = 8; j <= 14; ++j) {
        assert(f >> p);
        if (j == 9)
          assert(p >= (h ? 31 : 25));
      }
    }
  }
  cout << "Universal tails: " << n << " " << s << " " << t << endl;
  // Forbid both 81--83 and 82--83.
  Solver A("raw", 30);
  vector<int> m(A.G.size());
  for (U i = 2; i < A.G.size(); i++) {
    auto [o, a, b] = A.G[i];
    m[i] = o == 2                           ? min(m[a], m[b])
           : o == 1                         ? min(999, m[a] + m[b])
           : ((a | b) == 5 || (a | b) == 6) ? 999
                                            : 1;
  }
  assert(m.back() == 30);
  cout << "Avoiding both early edges costs at least 30." << endl;
  for (int hh = 0; hh < 2; hh++) {
    ifstream f(hh ? "Qw24" : "Rw24");
    for (int m = 0; m < 256; m++) {
      int k, p;
      assert(f >> k && k == m);
      for (int j = 8; j <= 14; j++) {
        assert(f >> p);
        if (j == 9)
          assert(p >= (hh ? 38 : 33));
        if (j == 8 && pc(m) <= 5)
          assert(p >= 61);
        if (j == 8 && pc(m) <= 6)
          assert(p >= 54);
      }
    }
  }
}
