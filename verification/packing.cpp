// C++17. Maximum number of labels retained in a cropped triangle.
// Independent of any code generator, certificate or external search engine.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N=112, H=13;
int tri(int n){return n*(n+1)/2;}
std::vector<int> memo((H+1)*(N+1)*(N+1)*(N+1),-1);
int pack(int h,int n,int a,int b){
    // x in [0,a), y in [0,b), x+y<n. Drop empty lines and use symmetry.
    if(n<=0 || a<=0 || b<=0) return 0;
    a=std::min(a,n); b=std::min(b,n);
    if(a>b) std::swap(a,b);
    n=std::min(n,a+b-1);
    if(h==0) return 1;
    int &out=memo.at(((h*(N+1)+n)*(N+1)+a)*(N+1)+b);
    if(out>=0) return out;
    // Separating one label is always possible. Nonconstant cuts are exhaustive.
    out=1;
    const int cap=std::min(1<<h,a*b-tri(std::max(0,a+b-1-n)));
    for(int dim=0;dim<2;++dim){
        for(int s=1;s<a;++s){
            const int left=pack(h-1,n,s,b);
            const int right=pack(h-1,n-s,a-s,b);
            out=std::max(out,left+right);
            if(out==cap) return out;
        }
        std::swap(a,b);
    }
    return out;
}
// Independently enumerate every absolute rectangle and cut on tiny grids.
int tiny(int h,int n,int x0,int x1,int y0,int y1){
    if(x0+y0>=n) return 0;
    if(!h) return 1;
    int best=1;
    for(int i=x0+1;i<x1;i++)
        best=std::max(best,tiny(h-1,n,x0,i,y0,y1)+tiny(h-1,n,i,x1,y0,y1));
    for(int j=y0+1;j<y1;j++)
        best=std::max(best,tiny(h-1,n,x0,x1,y0,j)+tiny(h-1,n,x0,x1,j,y1));
    return best;
}
}
int main(){
    int cases=0;
    for(int n=1;n<=7;++n)for(int a=1;a<=n;++a)for(int b=1;b<=n;++b)for(int h=0;h<=5;++h){
        if(pack(h,n,a,b)!=tiny(h,n,0,a,0,b))throw std::logic_error("small discrepancy");
        ++cases;
    }
    std::cout<<"PASS direct absolute-coordinate comparisons "<<cases<<"\n";
    std::cout<<"t sites full packed deletions omitted margin\n";
    for(int t=1;t<=6;++t){
        int m=77+t, full=tri(m), best=pack(12,m,m,m);
        int loss=full-best, margin=loss-t*t;
        if(margin<=0)throw std::logic_error("count does not rule out collision");
        std::cout<<t<<" "<<m<<" "<<full<<" "<<best<<" "<<loss<<" "<<t*t<<" "<<margin<<"\n";
    }
    if(tri(110)-pack(13,110,110,110)!=2)throw std::logic_error("110-site loss");
    int loss112=tri(112)-pack(13,112,112,112);
    if(loss112!=24)throw std::logic_error("unexpected depth-13 loss");
    std::cout<<"PASS at depth 13 on 112 sites the nonempty triangle requires "<<loss112<<" deletions\n";
    if(pack(10,39,39,39)!=tri(39)-1)throw std::logic_error("counterexample");
    std::cout<<"PASS at depth 10 one deletion can suffice on 39 nonempty labels per axis\n";
}
