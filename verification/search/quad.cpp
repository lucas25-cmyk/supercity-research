// ADD with an optional bound on selected sites up to threshold.
// Costs count all deletions and optionally charge a core deletion twice.
#include <bits/stdc++.h>
using namespace std;
using I = uint32_t;
struct Node {
  I v, z, o, a, b;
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
constexpr I NN = 1 << 25, M = 1 << 24, V = 128;
static Node B[NN];
I used = V;
static I ht[2 * NN];
struct Entry {
  uint64_t id;
  I v;
};
static Entry cache[M];
unsigned char D[NN], P[NN];
I K, E, threshold, F;
unsigned char pr[NN];
I mk(I v, I a, I b, I c, I e) {
  if (a == b && a == c && c == e)
    return a;
  int dist = min<int>(D[a], min({D[b], D[c], D[e]}) + (v <= threshold));
  if (dist > (int)K)
    return 0;
  int priv =
      min({(int)pr[a], pr[b] + (v <= threshold), (int)pr[c], (int)pr[e]});
  if (priv > F)
    return 0;
  uint64_t id = (uint64_t(v) << 54) | (uint64_t(a) << 27) | b;
  id ^= H{}(uint64_t(c) << 32 | e);
  I j = H{}(id) & (NN * 2 - 1);
  while (ht[j]) {
    auto &t = B[ht[j]];
    if (t.v == v && t.z == a && t.o == b && t.a == c && t.b == e)
      return ht[j];
    j = (j + 1) & (NN * 2 - 1);
  }
  if (used >= NN)
    abort();
  D[used] = dist;
  P[used] = min({P[a], P[b], P[c], P[e]});
  pr[used] = priv;
  B[used] = {v, a, b, c, e};
  return ht[j] = used++;
}
I app(I op, I a, I b, I cap, I k, I r) {
  if (P[a] > cap || D[a] > k || pr[a] > r)
    a = 0;
  if (P[b] > cap || D[b] > k || pr[b] > r)
    b = 0;
  if (a > b)
    swap(a, b);
  if (!a)
    return op ? b : 0;
  if (!op) {
    if (P[a] + P[b] > cap)
      return 0;
    if (a == 1)
      return b;
  } else if (a == b || a <= P[b] + 1u)
    return a;
  if (b < V)
    return op ? a : a + b - 1;
  uint64_t id =
      uint64_t(a | op << 31 | k << 25 | r << 29) << 32 | (b | cap << 25);
  auto &f = cache[H{}(id) & (M - 1)];
  if (f.id == id)
    return f.v;
  auto x = B[a], y = B[b];
  I v = min(x.v, y.v);
  I l = app(op, x.v == v ? x.z : a, y.v == v ? y.z : b, cap, k, r);
  I m = 0, p = 0, q = 0;
  if (k || v > threshold) {
    k -= v <= threshold;
    if (r || v > threshold)
      m = app(op, x.v == v ? x.o : a, y.v == v ? y.o : b, cap, k,
              r - (v <= threshold));
    if (v > threshold)
      p = q = m;
    else {
      p = app(op, x.v == v ? x.a : a, y.v == v ? y.a : b, cap, k, r);
      q = app(op, x.v == v ? x.b : a, y.v == v ? y.b : b, cap, k, r);
    }
  }
  I z = mk(v, l, m, p, q);
  f = {id, z};
  return z;
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  K = atoi(argv[1]);
  E = atoi(argv[2]);
  threshold = atoi(argv[5]);
  F = atoi(argv[6]);
  pr[0] = 99;
  for (I i = 0; i < V; i++) {
    B[i] = {999, 0, 0};
    D[i] = i ? 0 : 128;
    P[i] = i ? i - 1 : 128;
  }
  I n;
  ifstream in("raw", ios::binary);
  in.read((char *)&n, 4);
  I cutoff = atoi(argv[3]);
  I p = atoi(argv[4]);
  struct Gate {
    I v, z, o;
  };
  vector<Gate> G(n + 1);
  vector<I> cost(n + 1), out(n + 1, 99999), val(n + 1), ref(n + 1);
  cost[0] = 99999;
  for (I i = 0; i <= n; i++) {
    auto &[op, a, b] = G[i];
    in.read((char *)&G[i], 12);
    if (i >= 2)
      cost[i] = !op       ? (a >= 81 ? 1 + p * (b <= cutoff) : 999)
                : op == 1 ? cost[a] + cost[b]
                          : min(cost[a], cost[b]);
  }
  I T = E;
  out[n] = 0;
  ref[n] = 1;
  for (int i = n; i >= 2; i--) {
    auto [op, a, b] = G[i];
    if (!op || out[i] + cost[i] > T)
      continue;
    out[a] = min(out[a], out[i] + (op == 1 ? cost[b] : 0));
    ref[a]++;
    out[b] = min(out[b], out[i] + (op == 1 ? cost[a] : 0));
    ref[b]++;
  }
  auto collect = [&](I pos) {
    vector<I> conv(used);
    iota(conv.begin(), conv.begin() + V, 0);
    function<void(I)> visit = [&](I w) {
      if (w < V || conv[w])
        return;
      auto node = B[w];
      conv[w] = 1;
      visit(node.z);
      visit(node.o);
      visit(node.a);
      visit(node.b);
    };
    for (I i = 0; i <= pos; i++)
      if (ref[i])
        visit(val[i]);
    memset(ht, 0, sizeof ht);
    memset(cache, 0, sizeof cache);
    I past = used;
    used = V;
    for (I i = V; i < past; i++)
      if (conv[i])
        conv[i] =
            mk(B[i].v, conv[B[i].z], conv[B[i].o], conv[B[i].a], conv[B[i].b]);
    for (I i = 0; i <= pos; i++)
      if (ref[i])
        val[i] = conv[val[i]];
    cerr << "gc " << pos << " " << past << " -> " << used << endl;
  };

  val[1] = 1;
  for (I i = 2; i <= n; i++) {
    if (out[i] + cost[i] > T)
      continue;
    auto [op, a, b] = G[i];
    if (op)
      val[i] = app(op - 1, val[a], val[b], E - out[i], K, F);
    else {
      I t = 2 + p * (b <= cutoff);
      I h = mk(b, 0, b > threshold || F ? t : 0, t, t);
      I j = b > threshold ? h : mk(b, 0, F ? t : 0, t, 0);
      I k = b > threshold ? h : mk(b, 0, F ? t : 0, 0, t);
      val[i] = mk(a, 0, a > threshold || F ? h : 0, j, k);
    }
    if (op) {
      ref[a]--;
      ref[b]--;
    }
    if (i % 500000 == 0)
      cerr << i << " " << used << endl;
    if (used > 26500000) {
      collect(i);
      if (used > 26000000)
        return 1;
    }
  }
  collect(n);
  cout << val[n] << " " << (int)P[val[n]] << " " << (int)D[val[n]] << "\n";
  for (I i = V; i < used; i++)
    cout << B[i].v << " " << B[i].z << " " << B[i].o << " " << B[i].a << " "
         << B[i].b << "\n";
}
