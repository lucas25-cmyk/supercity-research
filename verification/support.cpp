// Evaluate shapes.cpp over endpoint supports with at most 12 right sites.
// Raw diagram output is a DAG with two terminals (0,1). On variable v,
// z means v absent from the support and o means present. No fingerprints
// decide an equality. Cache collisions only replace an old entry.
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
constexpr int K = 12;
// If a subfunction requires >12 selected variables even on its cheapest
// accepting path, its value on every relevant assignment is false.
// This replacement is exact on the full domain of interest in every
// enclosing expression. Outside that domain no value is claimed.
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
    throw runtime_error("diagram memory limit");
  D[used] = dist;
  B[used] = {v, a, b};
  return ht[j] = used++;
}
I combine(I op, I a, I b) {
  if (a > b)
    swap(a, b);
  if (a == b)
    return a;
  if (a < 2)
    return op == 0 ? (a == 0 ? 0 : b) : (a == 1 ? 1 : b);
  uint64_t id = uint64_t(a | op << 31) << 32 | b;
  auto &f = cache[H{}(id) & (M - 1)];
  if (f.id == id)
    return f.v;
  auto x = B[a], y = B[b];
  I v = min(x.v, y.v);
  I l = combine(op, x.v == v ? x.z : a, y.v == v ? y.z : b),
    r = combine(op, x.v == v ? x.o : a, y.v == v ? y.o : b);
  I z = mk(v, l, r);
  f = {id, z};
  return z;
}
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  I count, n;
  if (!(cin >> count >> n) || n >= count || count > 40000000)
    return 2;
  vector<I> val(count), ref(count);
  vector<Node> all(count);
  for (I i = 0; i < count; i++) {
    auto &[op, a, b] = all[i];
    if (!(cin >> op >> a >> b) || op > 2)
      return 2;
    if (op) {
      if (a >= i || b >= i)
        return 2;
      ref[a]++;
      ref[b]++;
    } else if (i >= 2 && (!a || a >= b || b > 112))
      return 2;
  }
  ref[n]++;
  // Grant all nine left contacts to every support. This can only help.
  auto leaf = [](I v) { return v <= 9 ? 1u : mk(v, 0, 1); };
  // Garbage collection keeps variables at their original physical sites.
  auto collect = [&](I pos) {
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
    for (I i = 0; i <= pos; i++)
      if (ref[i])
        visit(val[i]);
    memset(ht, 0, sizeof ht);
    memset(cache, 0, sizeof cache);
    I past = used;
    used = 2;
    for (I i = 2; i < past; i++)
      if (conv[i])
        conv[i] = mk(B[i].v, conv[B[i].z], conv[B[i].o]);
    for (I i = 0; i <= pos; i++)
      if (ref[i])
        val[i] = conv[val[i]];
    cerr << "gc " << pos << " " << past << " -> " << used << endl;
  };
  for (I i = 0; i < count; i++) {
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
    if (i % 1000000 == 0)
      cerr << i << " " << used << endl;
    if (used > 28500000) {
      collect(i);
      if (used > 28000000)
        return 1;
    }
  }
  collect(count - 1);
  cout << val[n] << '\n';
  for (I i = 0; i < used; i++)
    cout << B[i].v << " " << B[i].z << " " << B[i].o << "\n";
}
