// Counting distinct inventories admitting two disjoint double groups
// of sizes 10 or 11, and any nine further sites as three live triples.
#include <bits/stdc++.h>
using namespace std;
using U = uint32_t;
using L = uint64_t;
struct Marks {
  vector<L> v;
  Marks() : v(1u << 26) {}
  void add(U x) { v[x >> 6] |= 1ull << (x & 63); }
  // Boolean upward closure on the 32-cube, six low coordinates
  // within each word, the rest between paired words.
  void close() {
    for (auto &x : v) {
      for (unsigned k = 1; k < 64; k *= 2)
        x |= (x & (~0ull / ((1ull << k) + 1))) << k;
    }
    for (U k = 1; k < v.size(); k *= 2)
      for (U i = 0; i < v.size(); i += k + k)
        for (U j = i; j < i + k; ++j)
          v[j + k] |= v[j];
  }
  bool operator()(U x) const { return (v[x >> 6] >> (x & 63)) & 1; }
};
vector<U> loadMasks(string f, int k) {
  ifstream in(f);
  vector<U> v;
  U x;
  while (in >> x) {
    assert(__builtin_popcount(x) == k);
    v.push_back(x);
  }
  assert(v.size() == (k == 10 ? 9579 : 504721));
  assert(is_sorted(v.begin(), v.end()));
  return v;
}
int main() {
  auto X = loadMasks("s10", 10), Y = loadMasks("s11", 11);
  Marks small, medium, large;
  L xx = 0, xy = 0, yy = 0;
  for (U x : X)
    for (U z : X)
      if (x < z && !(x & z)) {
        small.add(x | z);
        xx++;
      }
  assert(xx == 13824);
  // Entry i of row j is true iff y_i omits site j.
  size_t n = (Y.size() + 63) / 64;
  vector<vector<L>> miss(32, vector<L>(n));
  for (size_t i = 0; i < Y.size(); ++i)
    for (int j = 0; j < 32; ++j)
      if (!(Y[i] >> j & 1))
        miss[j][i / 64] |= 1ull << (i % 64);
  vector<L> out(n);
  auto match = [&](U x, size_t last, Marks &result, L &pairs) {
    size_t length = (last + 63) / 64;
    fill_n(out.begin(), length, ~0ull);
    for (U t = x; t; t &= t - 1) {
      auto &row = miss[__builtin_ctz(t)];
      for (size_t j = 0; j < length; j++)
        out[j] &= row[j];
    }
    for (size_t j = 0; j < length; j++)
      for (L v = out[j]; v; v &= v - 1) {
        size_t k = 64 * j + __builtin_ctzll(v);
        if (k >= last)
          break;
        assert(!(x & Y[k]));
        result.add(x | Y[k]);
        pairs++;
      }
  };
  for (U x : X)
    match(x, Y.size(), medium, xy);
  for (size_t i = 0; i < Y.size(); i++)
    match(Y[i], i, large, yy);
  cout << "Disjoint pairs 10+10, 10+11, 11+11: " << xx << " " << xy << " " << yy
       << endl;
  small.close();
  medium.close();
  large.close();
  L totals[3] = {}, base = 0;
  int C[] = {1, 9, 36, 84, 126, 126, 84, 36, 9, 1};
  for (U j = 0; j < small.v.size(); j++) {
    for (L h = (small.v[j] | medium.v[j] | large.v[j]); h; h &= h - 1) {
      U mask = (j << 6) | __builtin_ctzll(h);
      int k = __builtin_popcount(mask);
      if (k > 30 && !(k == 31 && !(mask & 4)))
        continue;
      int t = small(mask) ? 0 : medium(mask) ? 1 : 2;
      for (int l = 0; l <= 9; l++)
        if (k + l >= 29 + t) {
          totals[t] += C[l];
          if (t == 0 && k <= 30)
            base += C[l];
        }
    }
  }
  assert(base == 322853138);
  cout << "New inventories by smallest pair size: " << totals[0] << " "
       << totals[1] << " " << totals[2] << endl;
  cout << "Distinct proven inventories: " << totals[0] + totals[1] + totals[2]
       << endl;
}
