"""Exact minimum-cost first OR followed by adaptive one-ended tests.
Positions are one-based. The only dependencies are Python 3.10+ standard libraries.
"""
from functools import cache
from itertools import chain
import argparse,json

def triangle(n):
    return n*(n+1)//2

def intervals(n):
    for i in range(1,n+1):
        for j in range(i,n+1):
            yield i,j

def axis(states,h):
    """Return False if impossible or if h<0. Cuts test min<=k or max>=k."""
    @cache
    def search(S,d):
        if d<0 or len(S)>1<<d:return False
        if len(S)<=1:return ('leaf', S[0] if S else None)
        for j in [0,1]:
            coords=sorted(set(z[j] for z in S))
            # For increasing cutoff the low child grows and the high child shrinks.
            lo,hi=0,len(coords)-2
            while lo<=hi:
                m=(lo+hi)//2
                v=coords[m]
                low=search(tuple(z for z in S if z[j]<=v),d-1)
                if low is False:
                    hi=m-1
                    continue
                high=search(tuple(z for z in S if z[j]>v),d-1)
                if high is False:
                    lo=m+1
                    continue
                if j==0:return ('prefix',v,low,high)
                return ('suffix',v+1,high,low)
        return False
    try:return search(tuple(states),h)
    finally:search.cache_clear()

def states(n,K):
    # Emptiness has min=n+1 and max=0. The two images can overlap.
    K=set(K)
    Y=[];N=[(n+1,0)]
    for i,j in intervals(n):
        if any(i<=p<=j for p in K):Y.append((i,j))
        if i not in K and j not in K:N.append((i,j))
    return Y,N

@cache
def unpooled(m,h):
    return axis(chain([(m+1,0)],intervals(m)),h) is not False

def required(n,h):
    # Only capacities up to n are needed.
    return next(k for k in range(n+1) if unpooled(n-k,h))

def circuit(n,h,K):
    y,no=states(n,K)
    a=axis(y,h);b=axis(no,h)
    if a is False or b is False:return None
    return ('pool',tuple(sorted(K)),a,b)

def execute(tree,contact):
    """contact receives ONE group of positions and returns its latched OR."""
    n,tree=tree
    while tree[0]!='leaf':
        tag,arg,y,z=tree
        if tag=='pool':group=arg
        elif tag=='prefix':group=range(1,arg+1)
        elif tag=='suffix':group=range(arg,n+1)
        else:raise ValueError('Unknown test')
        tree=y if contact(group) else z
    if tree[1] is None:raise ValueError('Inconsistent responses')
    return list(tree[1]) if tree[1][1] else []

def design(weights,depth,forced_size=None,fast=True):
    """Cost by contact, total depth including the first bit.
    Return None on infeasibility. A zero-contact root can be a constant test.
    """
    n=len(weights)
    if not n or type(depth)!=int or depth<1:raise ValueError('Positive depth and size required')
    if any(type(w)!=int or w<0 for w in weights):raise ValueError('Nonnegative integer costs required')
    weights=[0]+list(weights)
    depth=min(depth,2*n+1)
    h=depth-1
    k=required(n,h)
    if forced_size is not None:
        if type(forced_size)!=int or not 0<=forced_size<=n:raise ValueError('Invalid count')
        if forced_size<k:return None
        k=forced_size
    if triangle(n)-triangle(n-k)>1<<h:return None
    empty=(0,n+1,0)
    def price(K):return sum(weights[u] for u in K),tuple(K)
    def cheapest(sig):
        z,f,g=sig
        if z==0:return ()
        if z==1:return (f,)
        middle=sorted(range(f+1,g),key=lambda u:(weights[u],u))[:z-2]
        return (f,*sorted(middle),g)
    def signatures(k):
        if not k:yield empty
        elif k==1:
            for f in range(1,n+1):yield (1,f,f)
        else:
            for f in range(1,n-k+2):
                for g in range(f+k-1,n+1):
                    # Largest possible triangular sum of internal gaps puts all slack in one gap.
                    if triangle(n)-triangle(f-1)-triangle(n-g)-triangle(g-f+1-k)<=1<<h:
                        yield (k,f,g)
    def parts(sig,t):
        z,f,g=sig
        if z==0:yield empty,empty
        elif t<f:yield empty,sig
        elif t>=g:yield sig,empty
        else:
            for v in range(max(1,z-g+t),min(z-1,t-f+1)+1):
                w=z-v
                for u in ([f] if v==1 else range(f+v-1,t+1)):
                    for j in ([g] if w==1 else range(t+1,g-w+2)):
                        yield (v,f,u),(w,j,g)
    @cache
    def solve(a,b,c,d,L,R,prev,nxt,sig,s):
        # All relevant intervals [i,j] satisfy i<=R and j>=L.
        # The predecessor and successor stand for all external contacts.
        z,f,g=sig
        assert a<=b<=R and L<=c<=d and a<=d and L<=R+1
        assert not z or L<=f<=g<=R
        def image(T):
            return [(i,j) for i in range(a,b+1) for j in range(max(i,c),d+1)
                    if i<=prev or nxt<=j or any(i<=u<=j for u in T)]
        floor=cheapest(sig)
        forced=() if not z else (f,g)
        if fast or s==0 or z<=2 or g-f+1==z:
            necessary=image(forced)
            if len(necessary)>1<<s:return None
            if s==0:
                # All nonempty contact rectangles include (a,d).
                if z>2:
                    inner=[u for u in range(f+1,g) if len(image((*forced,u)))<=1]
                    if len(inner)<z-2:return None
                    floor=(f,*sorted(sorted(inner,key=lambda u:(weights[u],u))[:z-2]),g)
                return price(floor)
            if axis(image(floor),s) is not False:return price(floor)
            if z<=2 or g-f+1==z:return None
            if axis(necessary,s) is False:return None
        ans=None
        for side,u,v in [(0,a,b),(1,c,d)]:
            for cut in range(u,v):
                # Nonempty intervals in both children.
                if (not side and cut>=d) or (side and cut<a):continue
                t=max(L-1,min(cut,R))
                for left,right in parts(sig,t):
                    low=(a,min(b,cut),c,d if not side else cut)
                    high=(cut+1 if not side else a,b,max(c,cut+1),d)
                    x=solve(*low,L,t,prev,min(nxt,right[1]),left,s-1)
                    if x is None:continue
                    y=solve(*high,t+1,R,max(prev,left[2]),nxt,right,s-1)
                    if y is None:continue
                    pair=(x[0]+y[0],x[1]+y[1])
                    if ans is None or pair<ans:ans=pair
        return ans
    # Cheap sufficient witness. Any feasible (k+1)-contact envelope permits
    # deletion of its heaviest contact. Stop only if the global cost floor is met.
    if fast and forced_size is None and k>0 and k<n:
        lower=sum(sorted(weights[1:])[:k])
        for p in range(k+2):
            inside=(*range(1,p+1),*range(n-k+p,n+1))
            choice=tuple(sorted(sorted(inside,key=lambda i:weights[i])[:k]))
            if price(choice)[0]!=lower:continue
            t=circuit(n,h,choice)
            if t is not None:return dict(n=n,depth=depth,contacts=choice,cost=lower,states=0,tree=t)
    # Optional bounded prescreen. If interrupted by the visit limit the exact DP runs.
    if fast and k>=3 and k<=100:
        budget=25000;pool=[]
        target=triangle(n)-(1<<h)
        def visit(rem,gaps,offset,total,sites):
            nonlocal budget
            budget-=1
            if budget<0 or total+triangle(rem)<target:return
            if gaps==0:
                pool.append(price(sites));return
            for width in range(rem+1):
                if budget<0:return
                visit(rem-width,gaps-1,offset+width+1,total+triangle(width),sites+(offset+width,))
        visit(n-k,k,1,0,())
        if budget>=0:
            for cost,K in sorted(pool):
                t=circuit(n,h,K)
                if t is not None:return dict(n=n,depth=depth,contacts=K,cost=cost,states=0,tree=t)
            return None
    best=None
    for sig in sorted(signatures(k),key=lambda v:price(cheapest(v))):
        if best is not None and price(cheapest(sig))>=best:continue
        result=solve(1,n,1,n,1,n,0,n+1,sig,h)
        if result is not None and (best is None or result<best):best=result
    calls=solve.cache_info().currsize
    solve.cache_clear()
    if best is None:return None
    cost,K=best
    t=circuit(n,h,K)
    if t is None or len(K)!=k or price(K)!=best:raise ArithmeticError('Invalid reconstruction')
    return dict(n=n,depth=depth,contacts=K,cost=cost,states=calls,tree=t)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('depth',type=int,nargs='?',default=9)
    p.add_argument('--weights',nargs='+',type=int,default=[1000]+[1]*27)
    p.add_argument('--json',action='store_true')
    p.add_argument('--alarms',nargs='*',type=int,default=[7,12,24])
    a=p.parse_args()
    r=design(a.weights,a.depth)
    if a.json:print(json.dumps(r))
    elif r is None:print('No feasible first pool')
    else:
        print('Minimum cost',r['cost'],'contacts',r['contacts'],'depth at most',r['depth'])
        if all(1<=i<=r['n'] for i in a.alarms):
            def probe(group):
                out=any(i in a.alarms for i in group)
                print(tuple(group),'hit' if out else 'miss')
                return out
            print('Extreme alarms',execute((r['n'],r['tree']),probe))
