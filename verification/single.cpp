// The other mixed cases with one shared vertex.
// Diagram paths can skip variables. Add every one-site enlargement
// of a ten-site path to get the full family at size eleven.
#define SINGLE_CONTACT
#include "tens.cpp"
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  if(argc!=2)return 2;
  ifstream f(argv[1]);
  U root,x,l,r;
  if(!(f>>root))return 2;
  vector<Gate> dag;
  vector<int> dist;
  while(f>>x>>l>>r){
    if(dag.size()>=2 && (l>=dag.size()||r>=dag.size()||x<81||x>112))return 2;
    dist.push_back(dag.size()<2?(dag.empty()?99:0):min(dist[l],dist[r]+1));
    dag.push_back({x,l,r});
  }
  if(root>=dag.size()||dist[root]!=10)return 2;
  vector<U> ten,eleven;
  function<void(U,U,int)> visit=[&](U i,U s,int k){
    if(dist[i]>k)return;
    if(i==1){
      if(!k)eleven.push_back(s);
      else if(k==1){
        ten.push_back(s);
        for(U u=~s;u;u&=u-1)eleven.push_back(s|(u&-u));
      }else throw runtime_error("small set");
      return;
    }
    auto [j,a,b]=dag[i];
    visit(a,s,k);visit(b,s|(1u<<(j-81)),k-1);
  };
  visit(root,0,11);
  sort(eleven.begin(),eleven.end());
  eleven.erase(unique(eleven.begin(),eleven.end()),eleven.end());
  if(ten.size()!=9579)return 2;
  auto fits=[&](U m){
    // The support bound for twelve sites requires at least six core sites.
    if(!(~m & 0xfe000000u))return false;
    U i=root;
    while(i>1){
      auto [v,a,b]=dag[i];i=m>>(v-81)&1?b:a;
    }
    return i==1;
  };
  cout<<"ten and eleven "<<ten.size()<<" "<<eleven.size()<<endl;
  struct Triple{U a,b,c;};
  vector<Triple> q;
  map<U,vector<pair<U,int>>> work;
  auto add=[&](U A,U B,U C){
    q.push_back({A,B,C});
    work[B].push_back({B&C,4});work[C].push_back({B&C,4});
  };
  for(U u:ten)for(U v:eleven){
    U h=u&v,t=~(u|v);
    if(!h){
      if(__builtin_popcount(t>>25)>6)continue;
      for(U m=v;m;m&=m-1)if(fits(t|(m&-m)))add(u,v,t|(m&-m));
      for(U m=u;m;m&=m-1)if(fits(t|(m&-m)))add(v,u,t|(m&-m));
    }else if(!(h&(h-1))&&fits(t))add(t,u,v);
  }
  for(auto& [s,w]:work){
    sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());
  }
  cout<<"triples "<<q.size()<<" distinct triangle supports "<<work.size()<<endl;
  U n,k;
  if(!(cin>>n>>k)||n>40000000||k>=n)return 2;
  vector<Gate> g(n);
  for(U i=0;i<n;i++){
    auto &[op,a,b]=g[i];
    if(!(cin>>op>>a>>b)||op>2||(op&&(a>=i||b>=i)))return 2;
  }
  Test(project(g,k,12)).run(work);
  auto d=[&](U m,U h){
    auto &w=work.at(m);
    for(auto [z,p]:w)if(z==h)return p;
    return 5;
  };
  long count[3]={};
  int low[3]={10,10,10};
  for(auto [a,b,c]:q){
    int i=__builtin_popcount(a)-10;
    ++count[i];
    low[i]=min(low[i],d(b,b&c)+d(c,b&c));
  }
  for(int i=0;i<3;i++){
    cout<<"isolated "<<10+i<<" triples "<<count[i]<<" minimum capped sum "<<low[i]<<endl;
    if(!count[i]||low[i]<=4-i)return 1;
  }
  cout<<"PASS mixed one-contact overlap excluded after the two-ten case"<<endl;
}
