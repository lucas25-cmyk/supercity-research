// A negative check for the mixed case with two ten-site sides.
// Input: shapes.cpp output on stdin, support.cpp output at argv[1].
// A zero exit status is required. No search cutoff or randomness.
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
using L=uint64_t;
struct Gate { U op,a,b; };
struct Task { U S,H,d; };

// Specialize to right edges. A witness on k sites has at most k(k-1)/2
// edges. Discard only gates whose minimal inside and outside costs already
// exceed this bound. The two inputs of an AND have disjoint labels.
vector<Gate> project(const vector<Gate>& raw, U root, U k, bool directCap=false) {
  const U inf=100000,cap=directCap?k:k*(k-1)/2;
  vector<U> lo(root+1),out(root+1,inf),id(root+1);
  lo[0]=inf;
  for(U i=2;i<=root;i++){
    auto [op,a,b]=raw[i];
    lo[i]=!op?(a<81?inf:1):op==1?min(inf,lo[a]+lo[b]):min(lo[a],lo[b]);
  }
  out[root]=0;
  for(U i=root;i>=2;--i){
    auto [op,a,b]=raw[i];
    if(!op||out[i]+lo[i]>cap)continue;
    out[a]=min(out[a],out[i]+(op==1?lo[b]:0));
    out[b]=min(out[b],out[i]+(op==1?lo[a]:0));
  }
  vector<Gate> g(2);
  id[1]=1;
  for(U i=2;i<=root;++i){
    if(out[i]+lo[i]>cap)continue;
    auto [op,a,b]=raw[i];
    if(op){
      a=id[a];b=id[b];
      if(!a||!b){
        if(op==1)throw runtime_error("lost required input");
        id[i]=a+b;
        continue;
      }
    }else{
      if(a<81||a>=b||b>112)throw runtime_error("invalid edge");
      a=1u<<(a-81);b=1u<<(b-81);
    }
    id[i]=g.size();
    g.push_back({op,a,b});
  }
  if(id[root]+1!=g.size())throw runtime_error("root");
  return g;
}

// For a support S and marked part H, try retaining as droppable all
// edges inside each part, and all edges from H to a chosen subset of
// S minus H. The size of that subset prices the external neighborhood.
class Test {
  vector<Gate> g,small;
  vector<L> val,local;
  vector<U> mark,ix;
  U stamp=0;
  L bit=0;
  U trace(U i) {
    if(mark[i]==stamp)return ix[i];
    mark[i]=stamp;
    auto [op,a,b]=g[i];
    if(op==2){
      if(!(val[a]&bit))return ix[i]=trace(b);
      if(!(val[b]&bit))return ix[i]=trace(a);
    }
    if(op){a=trace(a);b=trace(b);}
    ix[i]=small.size();
    small.push_back({op,a,b});
    return ix[i];
  }
  bool evaluate(U H,U T,const L allow[32],unsigned n){
    for(U i=0;i<small.size();i++){
      auto [op,a,b]=small[i];
      if(op==1)local[i]=local[a]&local[b];
      else if(op==2)local[i]=local[a]|local[b];
      else if(!((a|b)&H)||!((a|b)&T))local[i]=~L(0);
      else local[i]=allow[__builtin_ctz((a|b)&T)];
    }
    return local.back()&(n==64?~L(0):(L(1)<<n)-1);
  }
  int price(U S,U H,int limit){
    U T=S^H;
    int ids[32],m=0;
    for(U z=T;z;z&=z-1)ids[m++]=__builtin_ctz(z);
    for(int d=0;d<=min(limit,m);d++){
      L allow[32]={};
      unsigned n=0;
      // Increasing integers with d set bits.
      for(int u=(1<<d)-1;u<(1<<m);){
        for(int z=u;z;z&=z-1)allow[ids[__builtin_ctz(z)]]|=L(1)<<n;
        if(++n==64){
          if(evaluate(H,T,allow,n))return d;
          n=0;memset(allow,0,sizeof allow);
        }
        if(!u)break;
        int c=u&-u,r=u+c;
        u=(((r^u)>>2)/c)|r;
      }
      if(n&&evaluate(H,T,allow,n))return d;
    }
    return limit+1;
  }
public:
  explicit Test(vector<Gate> G):g(move(G)),val(g.size()),mark(g.size()),ix(g.size()){}
  void run(map<U,vector<pair<U,int>>>&plan){
    vector<U> masks;
    for(auto& r:plan)masks.push_back(r.first);
    for(U p=0;p<masks.size();p+=64){
      L v[32]={};
      unsigned len=min<U>(64,masks.size()-p);
      for(U j=0;j<len;j++)
        for(U z=masks[p+j];z;z&=z-1)v[__builtin_ctz(z)]|=L(1)<<j;
      for(U i=2;i<g.size();i++){
        auto [op,a,b]=g[i];
        val[i]=op==1?(val[a]&val[b]):op==2?(val[a]|val[b]):
          (v[__builtin_ctz(a)]&v[__builtin_ctz(b)]);
      }
      for(U j=0;j<len;j++){
        U s=masks[p+j];
        bit=L(1)<<j;
        if(!(val.back()&bit)){plan[s].clear();continue;}
        ++stamp;small.clear();
        U last=trace(g.size()-1);
        if(last+1!=small.size())throw runtime_error("local root");
        local.resize(small.size());
        auto &q=plan[s];int keep=0;
        for(auto [h,limit]:q){
          int d=price(s,h,limit);
          if(d<=limit)q[keep++]={h,d};
        }
        q.resize(keep);
      }
    }
  }
};
#ifndef SINGLE_CONTACT
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  if(argc!=2)return 2;
  ifstream f(argv[1]);
  U r,v,a,b;if(!(f>>r))return 2;
  vector<Gate> dag;
  vector<int> dist;
  while(f>>v>>a>>b){
    if(dag.size()>=2 && (a>=dag.size()||b>=dag.size()||v<81||v>112))return 2;
    dist.push_back(dag.size()<2?(dag.empty()?99:0):min(dist[a],dist[b]+1));
    dag.push_back({v,a,b});
  }
  if(r>=dag.size()||dist[r]!=10)return 2;
  vector<U> words;
  function<void(U,U,int)> visit=[&](U i,U s,int k){
    if(dist[i]>k)return;
    if(i==1){if(!k)words.push_back(s);return;}
    auto [j,x,y]=dag[i];visit(x,s,k);visit(y,s|(1u<<(j-81)),k-1);
  };
  visit(r,0,10);
  map<U,vector<U>> mates;
  long cnt=0;
  for(U B:words)for(U A:words)if(!(A&B)){mates[B].push_back(A);cnt++;}
  cout<<"ten-site sets "<<words.size()<<" disjoint ordered pairs "<<cnt<<endl;
  if(words.size()!=9579||cnt!=27648)return 2;
  U n,root;
  if(!(cin>>n>>root)||root>=n||n>40000000)return 2;
  vector<Gate> g(n);
  for(U i=0;i<n;i++){
    auto &[op,x,y]=g[i];
    if(!(cin>>op>>x>>y)||op>2||(op&&(x>=i||y>=i)))return 2;
  }
  map<U,vector<pair<U,int>>> first,second;
  for(auto& [B,as]:mates)for(U h=B;h;h=(h-1)&B){
    int m=__builtin_popcount(h);
    if(m<=5)first[B].push_back({h,5-m});
  }
  Test(project(g,root,10)).run(first);
  long totals[6]={};
  for(auto& [B,q]:first)for(auto [h,d]:q)for(U A:mates[B]){
    U T=~(A|B)|h;
    int m=__builtin_popcount(h);
    totals[m]++;
    second[T].push_back({h,5-m-d});
  }
  for(int i=1;i<=5;i++)cout<<"intersection "<<i<<" after first price "<<totals[i]<<endl;
  cout<<"second supports "<<second.size()<<endl;
  if(second.empty())return 2;
  Test(project(g,root,17)).run(second);
  for(auto& [s,q]:second)if(!q.empty()){
    cout<<"surviving relaxation "<<s<<" "<<q.front().first<<endl;return 1;
  }
  cout<<"PASS no mixed configuration with A and B of size ten"<<endl;
}
#endif
