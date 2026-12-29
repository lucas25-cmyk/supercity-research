// C++17. Input is the exact Boolean expression from shapes.cpp.
// Each entry is the minimum number of cross edges at a right-edge
// budget. A value of 109 means any value >=109 or infinity.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<uint8_t,25>;
int main(){
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  unsigned count,root;
  if(!(cin>>count>>root)||count<2||root>=count||count>40000000) return 2;
  vector<Row> v(count);
  v[0].fill(109);
  v[1].fill(0);
  for(unsigned i=0;i<count;i++){
    unsigned op,a,b;
    if(!(cin>>op>>a>>b)||op>2) return 2;
    if(i<2) continue;
    if(!op){
      if(!a||a>=b||b>112||(a>9&&a<81)||(b>9&&b<81))return 2;
      v[i].fill(a<=9 && b>=81 ? 1:0);
      if(a>=81)v[i][0]=109;
      continue;
    }
    if(a>=i||b>=i) return 2;
    const auto &x=v[a],&y=v[b];
    auto &z=v[i];
    if(op==2) {
      for(int r=0;r<=24;r++)z[r]=min(x[r],y[r]);
    } else {
      z.fill(109);
      // A split only needs to be considered if x improved at s.
      for(int s=0;s<=24;s++)if(x[s]<109 && (!s||x[s]<x[s-1]))
        for(int r=s;r<=24;r++)z[r]=min<int>(z[r],x[s]+y[r-s]);
    }
  }
  cout<<"right-edge budget / minimum cross edges with left-left edges free\n";
  for(int r=0;r<=24;r++){
    cout<<r<<" "<<int(v[root][r])<<"\n";
    if(v[root][r]!=(r<2?108:r<8?68:r<24?34:0)) return 1;
  }
  cout<<"PASS\n";
}
