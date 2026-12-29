"""Cross-check all physical answer paths and a small reference implementation."""
import sys,json
from pathlib import Path
from functools import lru_cache
from itertools import combinations,chain
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parent))
from dispatch import choose,options,compile_tree,run
from band import Bank,family
import check_proof

if not __debug__:raise RuntimeError("Enable assertions")

for n,D,nplans,nreq in [(57,11,42,0),(116,13,2,14)]:
    designs=list(options(n))
    assert len(set(p for p,f in designs))==nplans
    mandatory=[i for i in range(1,n+1) if choose([1]*n,[i]) is None]
    assert mandatory==list(range(1,nreq//2+1))+list(range(n-nreq//2+1,n+1))
    assert choose([1]*n,[1,2]) is None
    paths=both=0;peak=0
    for P,flip in designs:
        # Force each layout to be the only usable set (or its subset).
        V=set(range(1,n+1));A=set(P)
        assert choose([1]*n,V-A) is not None
        tree=compile_tree(n,P,flip)
        plan={'n':n,'tree':tree}
        def exercise(active,expected):
            def read(group):
                if isinstance(group,range):
                    assert len(group)>0 and group.step==1 and (group.start==1 or group.stop==n+1)
                    assert 1<=group.start and group.stop<=n+1
                else:assert group==P
                return not active.isdisjoint(group)
            pair,calls=run(plan,read)
            assert pair==expected and 1<=calls<=D
            return calls
        peak=max(peak,exercise(set(),()))
        paths+=1
        for i in range(1,n+1):
            for j in range(i,n+1):
                base={i,j}
                peak=max(peak,exercise(base,(i,j)))
                paths+=1
                if base.isdisjoint(A):
                    z=next((z for z in P if i<z<j),None)
                    if z is not None:
                        peak=max(peak,exercise(base|{z},(i,j)))
                        paths+=1;both+=1
    assert peak==D
    print(f'PASS n={n} layouts={nplans} distinct first-answer/output paths={paths} ambiguous extras={both} peak reads={peak} mandatory={mandatory}')

# Reference recursion tries every physical cutoff. It never assumes the gap,
# trimming, count, pivot or diagonal dynamic programming rules.
rng=Random(5116)
problems=masks=grids=0
for n in range(1,10):
    sites=tuple(range(1,n+1))
    outputs=tuple((i,j) for i in sites for j in sites if i<=j)+((n+1,0),)
    allsets=list(chain.from_iterable(combinations(sites,k) for k in range(n+1)))
    def images(P):
        return (frozenset((i,j) for i,j in outputs if any(i<=x<=j for x in P)),
                frozenset((i,j) for i,j in outputs if i not in P and j not in P))
    pairs={P:images(P) for P in allsets}
    halves=[frozenset((i,j) for i,j in outputs if i<=k) for k in sites]+[
            frozenset((i,j) for i,j in outputs if j>=k) for k in sites]
    @lru_cache(None)
    def ok(S,h):
        if len(S)<=1:return True
        if h<=0 or len(S)>2**h:return False
        return any(ok(S&Y,h-1) and ok(S-Y,h-1) for Y in halves if S&Y and S-Y)
    for h in range(2*n.bit_length()+1):
        for m in range(n+1):
            ans=list(family(n,m,h))
            assert sorted(ans)==sorted(P for P in allsets if len(P)==n-m and len(pairs[P][0])<=2**h)
            grids+=1
        b=Bank(n,h+1)
        for j in (0,1,3,len(outputs)):
            F=frozenset(rng.sample(outputs,min(len(outputs),j)))
            w=[rng.randrange(8) for _ in sites]
            best=min(((sum(w[i-1] for i in P),len(P),P) for P,(hit,miss) in pairs.items()
                      if ok(hit|F,h) and ok(miss,h)),default=None)
            plan=b.design(w,F)
            actual=None if plan is None else (plan['cost'],len(plan['contacts']),plan['contacts'])
            assert best==actual,(n,h,w,F,best,actual)
            problems+=1;masks+=len(allsets)
    ok.cache_clear()
print(f'PASS brute-force comparison sites=1..9 screened families={grids} guarded and ordinary instances={problems} mask comparisons={masks}')
data=json.loads(Path(__file__).with_name('proofs.json').read_text())['57']
for key in ('miss38','miss39','envelope',next(s for s in data['roots'] if s.startswith('core'))):
    saved=data['roots'][key]
    data['roots'][key]=0
    try:check_proof.check(data,57,10,38,(4,16))
    except AssertionError:pass
    else:raise RuntimeError("False certificate accepted")
    data['roots'][key]=saved
print('PASS rejected four corrupted roots including both directions and an exclusion')
