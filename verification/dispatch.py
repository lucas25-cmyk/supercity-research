"""Compile the verified boundary witnesses into 1-based physical scan trees.
No false readings. Disabled contacts affect only the initial OR. Python 3.10+.
"""
import argparse,json
from pathlib import Path
from functools import lru_cache

@lru_cache(None)
def certificate(n):
    return json.loads(Path(__file__).with_name('proofs.json').read_text())[str(n)]

def options(n):
    if n not in (57,116):raise ValueError("Use 57 or 116 sites")
    p,q=(4,16) if n==57 else (7,32)
    E=tuple(range(1,p+1))+tuple(range(n+1-q,n+1))
    for flip in (False,True):
        for drop in ((0,)+E if n==57 else (0,)):
            yield tuple(sorted(n+1-i if flip else i for i in E if i!=drop)),flip

def choose(w,disabled=()):
    n=len(w)
    if any(type(v)!=int or v<0 for v in w):raise ValueError("Bad prices")
    ban=set(disabled)
    if any(type(i)!=int or not 1<=i<=n for i in ban):raise ValueError("Bad disabled position")
    return min(((sum(w[i-1] for i in P),len(P),P,f) for P,f in options(n)
                if ban.isdisjoint(P)),default=None)

def compile_tree(n,contacts,flip):
    """Keep the proof coordinates canonical and reflect each physical test if needed."""
    data=certificate(n)
    def loc(i):return n+1-i if flip else i
    P=set(map(loc,contacts))
    T=[i for i in range(1,n+1) if i not in P]
    def branch(hit):
        name=('envelope' if n==57 else 'delete8') if hit else ('miss38' if n==57 else 'miss77')
        if hit:
            S=[(i,j) for i in range(1,n+1) for j in range(i,n+1) if any(i<=p<=j for p in P)]
        else:
            S=[(i,j) for i in T for j in T if i<=j]+[(n+1,0)]
        def rec(index,points):
            if len(points)==1:
                i,j=points[0]
                return ('leaf',(loc(j),loc(i)) if flip else (i,j))
            if not index or not points:raise ValueError("Invalid witness")
            axis,k,u,v=data['pool'][index-1]
            if axis==0:
                cut=k if hit else T[min(k,len(T))-1]
                yes=[p for p in points if p[0]<=cut]
                no=[p for p in points if p[0]>cut]
            else:
                cut=n+1-k if hit else (T[n-k] if n-k<len(T) else n+1)
                yes=[p for p in points if p[1]>=cut]
                no=[p for p in points if p[1]<cut]
            if not yes:return rec(v,no)
            if not no:return rec(u,yes)
            return ('suffix' if bool(axis)!=flip else 'prefix',loc(cut),rec(u,yes),rec(v,no))
        return rec(data['roots'][name],S)
    return ('pool',contacts,branch(True),branch(False))

def design(w,disabled=()):
    best=choose(w,disabled)
    if best is None:return None
    price,count,P,flip=best
    n=len(w)
    return dict(n=n,deadline=11 if n==57 else 13,price=price,contacts=P,tree=compile_tree(n,P,flip))

def run(plan,read):
    """read receives only the physical group, and returns one OR bit."""
    tree=plan['tree'];n=plan['n'];calls=0
    while tree[0]!='leaf':
        tag,x,y,z=tree
        group=x if tag=='pool' else (range(1,x+1) if tag=='prefix' else range(x,n+1))
        tree=y if read(group) else z
        calls+=1
    return (tree[1] if tree[1][1] else ()),calls

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,choices=(57,116))
    p.add_argument('--disabled',type=int,nargs='*',default=[])
    p.add_argument('--alarms',type=int,nargs='*',default=[])
    p.add_argument('--weights',type=int,nargs='+')
    p.add_argument('--tree',action='store_true')
    a=p.parse_args()
    if a.weights is not None and len(a.weights)!=a.n:p.error('Supply one price per site')
    if any(i<1 or i>a.n for i in a.alarms):p.error('Alarm outside the bank')
    plan=design(a.weights or [1]*a.n,a.disabled)
    if plan:
        trace=[]
        def read(group):
            hit=not set(a.alarms).isdisjoint(group)
            trace.append([list(group) if not isinstance(group,range) else
                          {'first':group.start,'last':group.stop-1},int(hit)])
            return hit
        plan['endpoints'],plan['reads']=run(plan,read)
        plan['trace']=trace
        if not a.tree:del plan['tree']
    print(json.dumps(plan if plan else dict(feasible=False)))
