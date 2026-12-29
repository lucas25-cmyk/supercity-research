"""Generate the sharp-capacity certificates. No network. Run python -IB make_proof.py > proofs.json.
The independent verifier is check_proof.py. One side of reflected pairs is adequate.
"""
from pathlib import Path
from functools import lru_cache
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from band import Bank,tri

class Cert:
    def __init__(self,n,h):
        self.n=n;self.b=b=Bank(n,h+1);self.h=h;self.pool=[];self.keys={};self.roots={}
        self.x=[[0]+c+[b.all] for c in b.cuts]
    def add(self,v):
        if v not in self.keys:
            self.pool.append(v)
            self.keys[v]=len(self.pool)
        return self.keys[v]
    def witness(self,S,d):
        if S.bit_count()<=1:return 0
        code=self.b.decision(S,d)
        assert code>=0
        dim,t=divmod(code,self.n)
        a=S&self.x[dim][t+1]
        return self.add((dim,t+1,self.witness(a,d-1),self.witness(S-a,d-1)))
    @lru_cache(360000)
    def reject(self,S,d):
        if S.bit_count()>1<<d:return 0
        assert d>0
        node=[]
        for seq in self.x:
            # At the first failing lower half, the inclusive upper half must fail too.
            l,r=1,self.n+1
            while l<r:
                mid=(l+r)//2
                if self.b.decision(S&seq[mid],d-1)==-2:r=mid
                else:l=mid+1
            a=S&seq[l];b=S&~seq[l-1]
            assert self.b.decision(a,d-1)==-2 and self.b.decision(b,d-1)==-2
            node.extend((l,self.reject(a,d-1),self.reject(b,d-1)))
        return self.add(tuple(node))
    def claim(self,key,mask,ok):
        assert key not in self.roots
        assert (self.b.decision(mask,self.h)!=-2)==ok, (self.n,key,ok)
        self.roots[key]=(self.witness if ok else self.reject)(mask,self.h)
    def build(self):
        n=self.n;h=self.h
        m=self.b.m;k=n-m
        for j in (m,m+1):
            self.claim('miss'+str(j),sum(1<<u for u,(a,b) in enumerate(self.b.pts) if b<=j),j==m)
        if n==57:
            self.claim('envelope',self.b.image([*range(1,5),*range(42,58)]),True)
        if n==116:
            T={*range(1,9),*range(85,117)}
            for j in sorted(T):
                self.claim('delete'+str(j),self.b.image(T-{j}),j==8)
        for s in range(m//2+1):
            if s*(m-s)>(1<<h)-tri(n)+tri(m):break
            for a in range((k+s)//2+1):
                b=k+s-a
                bound={57:(4,16),116:(8,32)}.get(n)
                if bound and a<=bound[0] and b<=bound[1]: continue
                end=n+1-b
                core=sum(1<<i for i,(x,y) in enumerate(self.b.pts) if
                    (x<=a or end<=y) and (y-x>=s or x<=a<=y or x<=end<=y))
                self.claim(f'core{s}-{a}',core,False)
        self.reject.cache_clear();self.b.decision.cache_clear()
        print(n,len(self.pool),len(self.roots),file=sys.stderr,flush=True)
        return dict(pool=self.pool,roots=self.roots)
if __name__=='__main__':
    if not __debug__:raise ValueError('enable assertions')
    print(json.dumps({n:Cert(n,h).build() for n,h in [(57,10),(58,10),(116,12),(117,12)]},separators=(',',':')))
