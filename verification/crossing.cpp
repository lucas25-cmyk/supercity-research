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
const I NN = (1 << 22), M = (1 << 21);
static Node B[NN];
I used = 2;
static I ht[NN * 2];
struct Entry {
  uint64_t id;
  I v;
};
static Entry cache[M];
unsigned char D[NN] = {100, 0};
I mk(I v, I a, I b) {
  if (a == b)
    return a;
  int dist = min<int>(D[a], D[b] + 1);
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
// Functions of the set Y of right contacts used on edges to the left.
// rr = minimum count without any left edge. all, some permit any
// number of right edges. some requires at least one edge with a left end.
// none, one permit zero or at most one right edge respectively.
struct Result {I rr, all, some, none, one;};
I either(I a,I b) {return combine(1,a,b);}
I both(I a,I b) {return combine(0,a,b);}
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  I count, root;
  if (!(cin >> count >> root) || root>=count || count>40000000 || count<2)
    return 2;
  const I inf=100000;
  vector<Result> z(count);
  z[0]={inf,0,0,0,0};
  z[1]={0,1,0,1,1};
  for(I i=0;i<count;++i) {
    I op,a,b;
    if(!(cin>>op>>a>>b) || op>2) return 2;
    if(i<2) continue;
    if(!op) {
      if(!a || a>=b || b>112 || (a>9 && a<81) || (b>9 && b<81)) return 2;
      if(a>=81) z[i]={1,1,0,0,1};
      else {
        I v = b<=9 ? 1 : mk(b,0,1);
        z[i]={inf,v,v,v,v};
      }
      continue;
    }
    if(a>=i || b>=i) return 2;
    auto x=z[a],y=z[b];
    if(op==1)
      z[i]={min(inf,x.rr+y.rr),both(x.all,y.all),
            either(both(x.some,y.all),both(x.all,y.some)),both(x.none,y.none),
            either(both(x.one,y.none),both(x.none,y.one))};
    else
      z[i]={min(x.rr,y.rr),either(x.all,y.all),either(x.some,y.some),
            either(x.none,y.none),either(x.one,y.one)};
  }
  I t[33]={1};
  // Canonical diagrams for cardinality thresholds on 81,...,112.
  for(int v=112;v>=81;--v)
    for(int j=113-v;j>0;--j)t[j]=mk(v,t[j],t[j-1]);
  auto r=z[root];
  cout<<"no left edge, minimum right edges "<<r.rr<<"\n";
  cout<<"uses a left edge, minimum right contacts across "<<int(D[r.some])<<"\n";
  cout<<"at most one right edge, minimum across "<<int(D[r.one])<<"\n";
  cout<<"no right edge, minimum across "<<int(D[r.none])<<"\n";
  if(r.rr!=24 || r.some!=t[17] || r.one!=t[18] || r.none!=t[18])return 1;
  cout<<"PASS all three predicates equal their cardinality thresholds\n";
}
