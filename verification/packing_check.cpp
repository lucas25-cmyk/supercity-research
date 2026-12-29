// Bottom-up check using uncropped, ordered dimensions and no leaf pruning.
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
int key(int N,int A,int B){return N*113*113+A*113+B;}
int main(){
 vector<int> f(113*113*113),g(f.size());
 for(int n=1;n<=112;n++)for(int a=1;a<=112;a++)for(int b=1;b<=112;b++)f[key(n,a,b)]=1;
 for(int d=1;d<=13;d++){
  for(int n=1;n<=112;n++)for(int a=1;a<=112;a++)for(int b=1;b<=112;b++){
   int best=f[key(n,a,b)];
   for(int j=1;j<a&&j<n;j++)best=max(best,f[key(n,j,b)]+f[key(n-j,a-j,b)]);
   for(int j=1;j<b&&j<n;j++)best=max(best,f[key(n,a,j)]+f[key(n-j,a,b-j)]);
   g[key(n,a,b)]=best;
  }
  f.swap(g);
  if(d==10)cout<<"10 39 "<<f[key(39,39,39)]<<endl;
  if(d==12)for(int n=78;n<=83;n++)cout<<"12 "<<n<<" "<<f[key(n,n,n)]<<endl;
  if(d==13)cout<<"13 112 "<<f[key(112,112,112)]<<endl;
 }
}
