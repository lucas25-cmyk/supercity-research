// C++17. Extending a solvable set by one point, simultaneously for all points.
// Coordinates are physical, indexed from one. The extra state is (29,0).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Set {
 array<U,7> a{};
 void add(int i){a[i/64]|=U(1)<<(i%64);}
 bool has(int i) const {return (a[i/64]>>(i%64))&1;}
 int count()const{int n=0;for(auto v:a)n+=__builtin_popcountll(v);return n;}
 bool operator==(const Set&b)const{return a==b.a;}
 Set operator&(const Set&b)const{Set c;for(int i=0;i<7;++i)c.a[i]=a[i]&b.a[i];return c;}
 Set operator|(const Set&b)const{Set c;for(int i=0;i<7;++i)c.a[i]=a[i]|b.a[i];return c;}
 Set operator-(const Set&b)const{Set c;for(int i=0;i<7;++i)c.a[i]=a[i]&~b.a[i];return c;}
};
struct Hash{
 size_t operator()(const Set&s)const{
  U v=1;
  for(auto a:s.a){v^=(a^(a>>31))*0x9E3779B185EBCA87ULL;v=(v<<29)|(v>>35);v*=0xc2b2ae3d27d4eb4fULL;}
  return v^(v>>32);
 }
};
vector<pair<int,int>> pt;
vector<Set> cuts;
Set all;
unordered_map<Set,bool,Hash> cache[9];
unordered_map<Set,Set,Hash> ext[9];
bool possible(Set s,int d){
 int m=s.count();
 if(m<=1)return true;
 if(m>(1<<d))return false;
 auto& tab=cache[d];
 auto it=tab.find(s);if(it!=tab.end())return it->second;
 bool ok=false;
 for(auto&c:cuts){
  Set a=s&c;int k=a.count();
  if(!k || k==m || max(k,m-k)>(1<<(d-1)))continue;
  if(possible(a,d-1)&&possible(s-a,d-1)){ok=true;break;}
 }
 if(tab.size()>170000)tab.clear();
 tab.emplace(s,ok);return ok;
}
Set extra(Set s,int d){
 int m=s.count();
 if(!m)return all;
 if(!possible(s,d))return {};
 if(m==(1<<d))return s;
 if(possible(s,d-1))return all;
 auto& tab=ext[d];auto it=tab.find(s);if(it!=tab.end())return it->second;
 Set out=s;
 for(auto& c:cuts){
  Set a=s&c;int k=a.count(),cap=1<<(d-1);
  if(max(k,m-k)>cap)continue;
  Set b=s-a;
  if(!possible(a,d-1)||!possible(b,d-1))continue;
  if(k<cap)out=out|(extra(a,d-1)&c);
  if(m-k<cap)out=out|(extra(b,d-1)-c);
  if(out==all)break;
 }
 if(tab.size()>90000)tab.clear();
 tab.emplace(s,out);return out;
}
void show(int i){cout<<" ("<<pt[i].first<<","<<pt[i].second<<")";}
int main(int argc,char**argv){
 if(argc<3)return 2;
 int depth=atoi(argv[1]);
 if(depth<1||depth>5)return 2;
 vector<int> pool;for(int i=2;i<argc;i++)pool.push_back(atoi(argv[i]));
 for(int i=1;i<=28;i++)for(int j=i;j<=28;j++)pt.emplace_back(i,j);
 pt.emplace_back(29,0);
 Set base,miss;vector<int> rest;
 for(int z=0;z<int(pt.size());z++){
  auto [i,j]=pt[z];all.add(z);
  bool neg=true;
  for(int k:pool){if(i<=k&&k<=j)base.add(z);if(i==k||j==k)neg=false;}
  if(neg)miss.add(z);
  if(!base.has(z))rest.push_back(z);
 }
 for(int i=1;i<=28;i++){
  Set a,b;
  for(int z=0;z<int(pt.size());z++){
   if(pt[z].first<=i)a.add(z);
   if(pt[z].second>=i)b.add(z);
  }
  cuts.push_back(a);cuts.push_back(b);
 }
 // Central cuts first. The order does not affect the recurrence.
 sort(cuts.begin(),cuts.end(),[&](Set a,Set b){
  return abs((a&base).count()*2-base.count())<abs((b&base).count()*2-base.count());
 });
 if(!possible(base,8)||!possible(miss,8))return 3;
 cout<<"P";for(int i:pool)cout<<" "<<i;cout<<" | base "<<base.count()<<" residual "<<rest.size()<<endl;
 for(int k=1;k<=depth;k++){
  uint64_t count=0,fail=0;vector<int> v;Set first;
  auto rec=[&](auto&& self,int start,Set s,Set remaining)->void{
   if(int(v.size())==k-1){
    auto bad=remaining-extra(s,8);
    count+=remaining.count();fail+=bad.count();
    if(bad.count()&&fail==(unsigned)bad.count()){
      first=s;for(int i:rest)if(bad.has(i)){first.add(i);break;}
      cout<<"first obstruction";for(int i:rest)if(first.has(i))show(i);cout<<endl;
      if(possible(first,8))abort();
    }
    return;
   }
   int end=int(rest.size())-(k-1-int(v.size()));
   for(int j=start;j<end;++j){
    Set leaf;leaf.add(rest[j]);remaining=remaining-leaf;
    v.push_back(rest[j]);self(self,j+1,s|leaf,remaining);v.pop_back();
   }
  };
  rec(rec,0,base,all-base);
  cout<<"k "<<k<<" combinations "<<count<<" failures "<<fail<<endl;
  if(fail)break;
 }
}
