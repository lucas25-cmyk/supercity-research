// Independent final rejection. No inside/outside pruning or gate compression.
// Each input line gives the supports of one triangle.
#include "window_rows.h"

int main() {
  std::ifstream in("raw",std::ios::binary);
  U end;
  in.read(reinterpret_cast<char*>(&end), sizeof end);
  std::vector<N> circuit(end+1);
  in.read(reinterpret_cast<char*>(circuit.data()),circuit.size()*sizeof(N));
  assert(in && end > 1);
  std::vector<int> cost(end+1);
  cost[0]=10000;
  cost[1]=0;
  std::map<U,Row> fixed;
  for (int k:{10,11})
    for(auto& x:read(k)) fixed.emplace(x.v,x);
  U a,b,c;
  int rows=0;
  while (cin>>a>>b>>c) {
    assert(!(a&b&c) && pc(a|b|c)==20);
    int sum=0;
    for (int t=0;t<3;++t) {
      for(U j=2;j<=end;j++){
        auto [op,l,r]=circuit[j];
        if (op==1) cost[j]=min(10000,cost[l]+cost[r]);
        else if(op==2) cost[j]=min(cost[l],cost[r]);
        else {
          cost[j]=10000;
          if (l<81) continue;
          assert(l<r && r<=112);
          U x=1u<<(l-81), y=1u<<(r-81);
          if (!(a&x) || !(a&y)) continue;
          if (((b&x)&&(c&y)) || ((b&y)&&(c&x))) continue;
          if (fixed.count(b) && (fixed.at(b).E[l-81]&y)) continue;
          if (fixed.count(c) && (fixed.at(c).E[l-81]&y)) continue;
          cost[j]=1;
        }
      }
      sum+=cost[end];
      cout<<cost[end]<<" ";
      swap(a,b); swap(b,c);
    }
    int x=pc(a)-10,y=pc(b)-10,z=pc(c)-10;
    int cap=90-x*y-y*z-z*x;
    cout<<cap<<"\n";
    assert(sum>cap);
    ++rows;
  }
  assert(cin.eof());
  cerr<<"Direct rejections: "<<rows<<endl;
}
