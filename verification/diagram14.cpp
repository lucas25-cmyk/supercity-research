#include <bits/stdc++.h>
using namespace std;
using I = uint32_t;
struct Node {
  I v, z, o;
};
struct H {
  size_t operator()(uint64_t x) const {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }
};
const I NN = (1 << 25), M = (1 << 24);
static Node B[NN];
I used = 2;
static I ht[NN * 2];
struct Entry {
  uint64_t id;
  I v;
};
static Entry cache[M];
unsigned char D[NN] = {100, 0};
int K;
I mk(I v, I a, I b) {
  if (a == b)
    return a;
  int dist = min<int>(D[a], D[b] + 1);
  if (dist > K)
    return 0;
  uint64_t id = (uint64_t(v) << 54) | (uint64_t(a) << 27) | b;
  I j = H{}(id) & (NN * 2 - 1);
  while (ht[j]) {
    auto &t = B[ht[j]];
    if (t.v == v && t.z == a && t.o == b)
      return ht[j];
    j = (j + 1) & (NN * 2 - 1);
  }
  if (used >= NN)
    abort();
  D[used] = dist;
  B[used] = {v, a, b};
  return ht[j] = used++;
}
I combine(I op, I a, I b, int k = K) {
  if (k < 0)
    return 0;
  if (D[a] > k)
    a = 0;
  if (D[b] > k)
    b = 0;
  if (a > b)
    swap(a, b);
  if (a == b)
    return a;
  if (a < 2)
    return op == 0 ? (a == 0 ? 0 : b) : (a == 1 ? 1 : b);
  uint64_t id = uint64_t(a | op << 31 | k << 25) << 32 | b;
  auto &f = cache[H{}(id) & (M - 1)];
  if (f.id == id)
    return f.v;
  auto x = B[a], y = B[b];
  I v = min(x.v, y.v);
  I l = combine(op, x.v == v ? x.z : a, y.v == v ? y.z : b, k),
    r = combine(op, x.v == v ? x.o : a, y.v == v ? y.o : b, k - 1);
  I z = mk(v, l, r);
  f = {id, z};
  return z;
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  string mode = argc > 1 ? argv[1] : "rt";
  K = atoi(argv[2]);
  I n;
  cin >> n;
  vector<I> val(n + 1), ref(n + 1);
  vector<Node> all(n + 1);
  for (auto &[op, a, b] : all) {
    cin >> op >> a >> b;
    if (op) {
      ref[a]++;
      ref[b]++;
    }
  }
  ref[n]++;
  auto leaf = [&](I v) {
    if (v <= 9)
      return 0u;
    if (mode == "rev")
      v = 113 - v;
    if (mode == "inter")
      v = v < 97 ? (97 - v) * 2 - 1 : (v - 96) * 2;
    return mk(v, 0, 1);
  };
  auto collect = [&](int pos) {
    vector<I> conv(used);
    conv[1] = 1;
    function<I(I)> visit = [&](I w) {
      if (w < 2 || conv[w])
        return conv[w];
      auto node = B[w];
      conv[w] = 1;
      visit(node.z);
      visit(node.o);
      return 1u;
    };
    for (int i = 0; i <= pos; i++)
      if (ref[i])
        visit(val[i]);
    memset(ht, 0, sizeof ht);
    memset(cache, 0, sizeof cache);
    I past = used;
    used = 2;
    for (I i = 2; i < past; i++)
      if (conv[i])
        conv[i] = mk(B[i].v, conv[B[i].z], conv[B[i].o]);
    for (int i = 0; i <= pos; i++)
      if (ref[i])
        val[i] = conv[val[i]];
    cerr << "gc " << pos << " " << past << " -> " << used << endl;
  };
  for (I i = 0; i <= n; i++) {
    auto [op, a, b] = all[i];
    if (i < 2)
      val[i] = i;
    else
      val[i] =
          op ? combine(op - 1, val[a], val[b]) : combine(0, leaf(a), leaf(b));
    if (op) {
      ref[a]--;
      ref[b]--;
    }
    if (i % 500000 == 0 || (i >= 19000000 && i % 10000 == 0) || i == 0)
      cerr << i << " " << used << endl;
    if (used > 28500000) {
      collect(i);
      if (used > 28000000)
        return 1;
    }
  }
  collect(n);
  cout << val[n] << '\n';
  for (I i = 0; i < used; i++)
    cout << B[i].v << " " << B[i].z << " " << B[i].o << "\n";
}
