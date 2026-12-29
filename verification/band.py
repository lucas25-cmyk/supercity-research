"""Exact calibrated weighted design by large-gap screening.
1-based sites. A declared empty output is (n+1,0). Python 3.10+.
"""
import argparse,json,math
from functools import lru_cache
from itertools import combinations

def tri(n):return n*(n+1)//2
def family(n,m,h):
    """Enumerate all candidates surviving the unguarded leaf test, without duplicates."""
    k=n-m
    slack=(1<<h)-tri(n)+tri(m)
    if slack<0:return
    if m==0:
        yield tuple(range(1,n+1))
        return
    if 4*slack<m*m:
        # There is exactly one gap longer than m/2.
        for s in range((m-1)//2+1):
            if s*(m-s)>slack:break
            g=m-s
            # List the g omitted cells first. The adjacent cells must be selected.
            for first in range(1,n-g+2):
                slots=[j for j in range(1,n+1) if not first<=j<first+g]
                possible=[j for j in slots if j not in (first-1,first+g)]
                for extra in combinations(possible,s):
                    gain=run=0;prev=-1
                    for j in extra:
                        run=run+1 if j==prev+1 else 1
                        gain+=run;prev=j
                    if tri(m)-tri(g)-gain<=slack:
                        yield tuple(x for x in slots if x not in extra)
        return
    def rec(left,need,base,acc):
        if tri(left)<need:return
        if len(acc)==k:
            yield acc
            return
        for i in range(left+1):
            if tri(i)+tri(left-i)>=need:
                yield from rec(left-i,need-tri(i),base+i+1,acc+(base+i,))
    yield from rec(m,tri(n)-(1<<h),1,())

class Bank:
    def __init__(self,n,d):
        if not (type(n)==int and 1<=n<=400 and type(d)==int and d>=1):
            raise ValueError("Use 1 through 400 sites and a positive integer total deadline.")
        self.n=n; self.d=d;self.h=min(d-1,2*n.bit_length())
        pts=[(a,b) for a in range(1,n+1) for b in range(a,n+1)]+[(n+1,0)]
        self.pts=pts;self.loc={p:i for i,p in enumerate(pts)}
        def bits(pred):return sum(1<<t for t,(x,y) in enumerate(pts) if pred(x,y))
        self.all=(1<<len(pts))-1
        pre=[bits(lambda x,y:x<=k) for k in range(n+1)]
        end=[bits(lambda x,y:y>=k) for k in range(n+2)]
        cuts=[pre[1:],list(reversed(end[1:n+1]))]
        self.cuts=cuts
        self.hits=[0]+[pre[i]&end[i] for i in range(1,n+1)]
        @lru_cache(210000)
        def decision(s,h):
            if s.bit_count()<=1:return -1
            if s.bit_count()>1<<h:return -2
            cap=1<<(h-1)
            for side,seq in enumerate(cuts):
                l=0;r=n-1
                while l<=r:
                    j=(l+r)//2
                    a=s&seq[j];b=s^a
                    if not a or b.bit_count()>cap:
                        l=j+1;continue
                    if not b or a.bit_count()>cap:
                        r=j-1;continue
                    if decision(a,h-1)==-2:
                        r=j-1;continue
                    if decision(b,h-1)==-2:
                        l=j+1;continue
                    return side*n+j
            return -2
        self.decision=decision
        # The m-site subproblem is the original order restricted to 1,...,m.
        m=min(n,(math.isqrt(1+8*((1<<self.h)-1))-1)//2)
        while m and decision(bits(lambda x,y:y<=m),self.h)==-2:m-=1
        self.m=m;self.k=n-m
    def image(self,P):
        y=0
        for i in P:y|=self.hits[i]
        return y
    def guard(self,F):
        try:return sum(1<<self.loc[z] for z in set(map(tuple,F)))
        except (KeyError,TypeError) as e:raise ValueError("Invalid declared output") from e
    def census(self,F=(),collect=False):
        n,h=self.n,self.h
        fault=self.guard(F)
        cnt=ok=0;valid=[]
        for P in family(n,self.m,h):
            cnt+=1
            if self.decision(self.image(P)|fault,h)!=-2:
                ok+=1
                if collect:valid.append(P)
        return dict(n=n,deadline=self.d,capacity=self.m,contacts=self.k,
            space=math.comb(n,self.k),screened=cnt,feasible=ok,layouts=valid)
    def tree(self,s,h):
        k=self.decision(s,h)
        if k==-2:raise ValueError('infeasible')
        if k==-1:return ('leaf',self.pts[s.bit_length()-1] if s else None)
        side,j=divmod(k,self.n)
        a=s&self.cuts[side][j]
        return ('suffix' if side else 'prefix',self.n-j if side else j+1,
            self.tree(a,h-1),self.tree(s^a,h-1))
    def design(self,w,F=()):
        if len(w)!=self.n or any(type(x)!=int or x<0 for x in w):raise ValueError('Check costs')
        f=self.guard(F)
        best=None
        for P in family(self.n,self.m,self.h):
            item=(sum(w[i-1] for i in P),P)
            if best and best<=item:continue
            if self.decision(self.image(P)|f,self.h)!=-2:best=item
        if best is None:return None
        cost,P=best
        miss=sum(1<<i for i,(x,y) in enumerate(self.pts) if x not in P and y not in P)
        return dict(contacts=P,cost=cost,tree=('pool',P,
                    self.tree(self.image(P)|f,self.h),self.tree(miss,self.h)))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="?",default=28)
    p.add_argument("deadline",type=int,nargs="?",default=9)
    p.add_argument("--guard",nargs='*',default=[],help='space-separated endpoint pairs like 8,9 10,12')
    p.add_argument("--weights",type=int,nargs='+')
    p.add_argument("--trees",action='store_true')
    p.add_argument("--count",action='store_true')
    a=p.parse_args()
    F=[tuple(map(int,x.split(','))) for x in a.guard]
    b=Bank(a.n,a.deadline)
    if a.count:out=b.census(F)
    else:
        out=b.design(a.weights if a.weights else [1]*a.n,F)
        if out and not a.trees:del out['tree']
    print(json.dumps(out))
if __name__=='__main__':main()
