"""Independent decision-tree oracle by bit sets, exhaustively tries all cuts.
Does not use the production cost recurrence to decide feasibility.
"""
import json,random,sys
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parent))
import optimize as opt

def fresh(n):
    pairs=[(i,j) for i in range(1,n+1) for j in range(i,n+1)]+[(n+1,0)]
    def mask(pred):return sum(1<<u for u,(i,j) in enumerate(pairs) if pred(i,j))
    hit={p:mask(lambda i,j:i<=p<=j) for p in range(1,n+1)}
    absent={p:mask(lambda i,j:p==i or p==j) for p in hit}
    cuts=[mask(lambda i,j:i<=p) for p in hit]+[mask(lambda i,j:j>=p) for p in hit]
    @lru_cache(maxsize=200000)
    def decide(s,h):
        if s.bit_count()<=1:return True
        if h<=0 or s.bit_count()>1<<h:return False
        for c in cuts:
            a=s&c;b=s^a
            if not a or not b or max(a.bit_count(),b.bit_count())>1<<(h-1):continue
            if decide(a,h-1) and decide(b,h-1):return True
        return False
    def cost(K,h):
        a=0;b=(1<<len(pairs))-1
        for p in K:a|=hit[p];b&=~absent[p]
        return decide(a,h) and decide(b,h)
    return cost

def exhaustive():
    cases=0;allmasks=0;direct=0;states=0
    for n in range(1,11):
        oracle=fresh(n)
        for h in range(0,8):
            by_size=[]
            for k in range(n+1):
                good=[]
                for K in combinations(range(1,n+1),k):
                    allmasks+=1
                    if oracle(K,h):good.append(K)
                by_size.append(good)
            for seed in [0,1]:
                rng=random.Random(n*100+h+seed*10000)
                w=[rng.randrange(8) for _ in range(n)]
                for k in [None,*range(n+1)]:
                    candidates=by_size[k] if k is not None else sum(by_size,[])
                    want=min((sum(w[i-1] for i in K) for K in candidates),default=None)
                    for fast in [False,True]:
                        got=opt.design(w,h+1,k,fast)
                        cases+=1
                        if (got and got['cost'])!=want:raise AssertionError((n,h,w,k,fast,want,got))
                        if got:
                            if not oracle(got['contacts'],h):raise AssertionError('Bad mask')
                            states+=got['states']
        if n<=9:
            for b in range(1<<n):
                S=[i+1 for i in range(n) if b>>i&1]
                # A mask can hit a point iff at least one support with those endpoints hits.
                for K in (S,[1],[n],[]):
                    Y,N=opt.states(n,K)
                    if ((min(S),max(S)) if S else (n+1,0)) not in (Y if set(S)&set(K) else N):
                        raise AssertionError('Model image')
                    direct+=1
    return dict(oracle_mask_depth_pairs=allmasks,optimizer_comparisons=cases,dp_states=states,support_checks=direct)

def screen(n,k,h):
    # Enumerate gap vectors with enough miss-only endpoint pairs for a hit subtree.
    # For the remaining free positions, concentrating all of them in one gap is an upper bound.
    def T(a):return a*(a+1)//2
    target=T(n)-(1<<h)
    def options(m,r,offset,s):
        if s+T(m)<target:return
        if r==0:
            yield ();return
        for a in range(m+1):
            for z in options(m-a,r-1,offset+a+1,s+T(a)):
                yield (offset+a,)+z
    oracle=fresh(n)
    possible=0;ok=[]
    for K in options(n-k,k,1,0):
        possible+=1
        if oracle(K,h):ok.append(K)
    if n==14 and set(ok)!={(1,11,12,13,14),(1,2,3,4,14)}:raise AssertionError(ok)
    if n==28 and len(ok)!=24:raise AssertionError(ok)
    return dict(n=n,k=k,depth=h+1,space=comb(n,k),after_leaf_bound=possible,successful=len(ok),masks=ok)

def replay():
    w=[1000]+[1]*27
    r=opt.design(w,9)
    if r['cost']!=9:raise AssertionError('Minimum')
    n=r['n'];cases=0
    for h in (0,1,2,3):
        for S in combinations(range(1,n+1),h):
            def run(nodes):
                calls=[]
                def read(group):
                    calls.append(1)
                    return bool(set(group)&set(nodes))
                ans=opt.execute((n,r['tree']),read)
                if ans!=([min(nodes),max(nodes)] if nodes else []) or len(calls)>9:
                    raise AssertionError((nodes,ans))
            run(S);cases+=1
    return dict(depth=9,contacts=r['contacts'],cost=r['cost'],tests=cases)

if __name__=='__main__':
    print(json.dumps(dict(design=replay(),small=exhaustive(),census=[screen(14,5,6),screen(28,9,8)]),indent=2))
