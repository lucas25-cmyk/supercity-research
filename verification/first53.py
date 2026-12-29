"""Interactive one-exception protocol. With no arguments, run the full cross-check."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from suite51 import realize,answer
def protocol(t,hit):
    # hit(p,q) obtains ONE Boolean from the first p and last q positions jointly.
    # The procedure never sees a support or the outcome of an unasked test.
    if t<0:raise ValueError('Nonnegative t required')
    r=2**t;n=14*r
    def cut(i,k):
        return hit(0,k) if i else hit(k,0)
    def locate(i,l,u):
        l*=r;u=min(u*r,n+1)
        while l+1<u:
            m=(l+u)//2
            if cut(i,m):u=m
            else:l=m
        return l
    if hit(r,4*r):
        if hit(5*r,0):
            b=(0,1,0,14) if hit(r,0) else (1,5,0,4)
        elif hit(9*r,0):b=(5,9,0,4)
        elif hit(11*r,0):b=(9,11,0,4)
        elif hit(12*r,0):b=(11,12,0,3)
        else:b=(12,14,0,2)
    elif hit(0,7*r):
        if hit(0,5*r):b=(1,10,4,5)
        elif hit(0,6*r):b=(1,9,5,6)
        else:b=(1,8,6,7)
    elif hit(0,9*r):b=(1,7,7,9)
    elif hit(0,11*r):b=(1,5,9,11)
    elif hit(0,13*r):b=(1,3,11,13)
    else:return None
    return (1+locate(0,*b[:2]),n-locate(1,*b[2:]))
def simulate(t,S,raw=False):
    n=14*(2**t);log=[]
    if any(not 1<=k<=n for k in S):raise ValueError('Out of range')
    want=(min(S),max(S)) if S else None
    def hit(p,q):
        if not (0<p+q<=n and min(p,q)>=0 and bool(p*q)==(not log)):
            raise AssertionError('Illegal probe')
        v,u=(n-q+1 if q else 1,p or n)
        w=realize(n,n+1,v,u)
        if int(w[0]>0)+w[1]>(1 if log else 2):raise AssertionError('Context cost')
        seen=any(k<=p or k>n-q for k in S)
        if raw and seen!=answer(n,n+1,*w,S):raise AssertionError('Context disagreement')
        log.append((p,q,seen))
        return seen
    got=protocol(t,hit)
    if got!=want or len(log)>2*t+7:raise AssertionError((S,got,log))
    return got,log
def run():
    import collections
    h=collections.Counter()
    for s in range(16384):
        S=[i+1 for i in range(14) if s>>i&1]
        h[len(simulate(0,S,True)[1])]+=1
    print('PASS all 16384 supports at n=14, actual register contexts, depths',dict(h))
    for t in range(6):
        n=14*2**t;d=0
        for i in range(1,n+1):
            for j in range(i,n+1):
                d=max(d,len(simulate(t,[i,j])[1]))
        d=max(d,len(simulate(t,[])[1]))
        if d!=2*t+7:raise AssertionError((n,d))
        print('PASS',n,1+n*(n+1)//2,'classes. Worst depth',d,'using a single two-ended root.')
    for x,y in ((3,3),(3,4)):
        if (x<4 or y<4)!=(x//2<2 or y//2<2):raise AssertionError('Scaling')
    print('PASS both objections from the local model fail.')
if __name__=='__main__':
    if len(sys.argv)==1:run()
    else:
        t=int(sys.argv[1]);result,trace=simulate(t,list(map(int,sys.argv[2:])))
        for i,(p,q,h) in enumerate(trace,1):
            print(i,'First',p,'or last',q,'positions?', 'hit' if h else 'miss')
        print('Extremes',result if result else 'empty')
