"""Run with Python 3.10+ and assertions. No network. --all-words adds a complete rank round-trip."""
import sys
from pathlib import Path
from itertools import combinations
from random import Random
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parent))
import advice as a
from band import Bank
if not __debug__:raise RuntimeError("Enable assertions")
assert 2**22 < a.choices <= 2**23
assert a.templates(112)[0]==a.C
rng=Random(23112)
def check(D,S,h):
    row=a.simulate(D,S,h)
    assert row['endpoints']==((min(S),max(S)) if S else ())
    assert row['reads']==1+len(row['scans'])<=h
    assert row['report']<1<<row['bits']
    return row['reads']

if '--all-words' in sys.argv:
    for word in range(a.choices):
        assert a.rank6(a.unrank6(word))==word
    print('PASS all',a.choices,'23-bit rank round-trips',flush=True)
cases=[(),(1,),a.C[:6],a.C[-6:],(1,2,3,4,110,111),a.C[::7]]
for h in (13,14,15):
    peak=paths=0
    for D in cases:
        active=set(a.C)-set(D)
        peak=max(peak,check(D,set(),h));paths+=1
        for i in range(1,113):
            for j in range(i,113):
                S={i,j}
                peak=max(peak,check(D,S,h));paths+=1
                if S.isdisjoint(active):
                    x=next((x for x in active if i<x<j),None)
                    if x:
                        peak=max(peak,check(D,S|{x},h));paths+=1
    assert peak==h
    print('PASS',h,'responses',paths,'representative answer classes, peak',peak)
for _ in range(10000):
    D=set(rng.sample(a.C,rng.randrange(7)))
    S=set(rng.sample(range(1,113),rng.randrange(113)))
    if rng.randrange(2):S-=set(a.C)-D
    x=a.encode(D,13)
    assert D<=set(a.unrank6(x))
    for h in (13,14,15):check(D,S,h)
print('PASS 30000 seeded replays including gap, failure and empty cases')
# Counterexample to extending the injectivity claim unconditionally to other depths.
B=Bank(39,11)
def possible(U):
    return sum(1<<idx for idx,(i,j) in enumerate(B.pts) if j==0 or (i in U and j in U))
S=set(range(1,40))
X=possible(S-{5})|possible(S-{6})
assert B.m==38 and B.all^X==1<<B.loc[5,6] and B.decision(X,10)!=-2
print('PASS depth-10 shared miss tree on two distinct maximum-size miss sets, omitting only pair (5,6)')
# Alternative, independently generated 109-site witness verified by every possible output.
def read109(i,j):
    T=a.template109();d=0
    while T[0]!='answer':
        tag,r,u,v=T
        T=u if (i<=r if tag=='prefix' else j>=r) else v
        d+=1
    assert T[1]==((i,j) if j else ()) and d<=13
for i in range(1,110):
    for j in range(i,110):read109(i,j)
read109(110,0)
print('PASS all 5996 labels of the 109-site miss template')
for r in (1,2,4,8,16,32,64,128):
    assert comb(32*r,6*r) >= 2**(12*r)*comb(9*r-1,6*r)
    assert comb(112*r,6*r) >= 2**r*comb(95*r,6*r)
print('PASS both ratio inequalities at eight dyadic scales')

# The 13-scan group witnesses must separate the whole downward envelope of
# possible miss labels, including singleton alarms even on the named group.
for word,G in enumerate(a.groups,3):
    count=0
    for i,j in [(113,0)]+[(i,j) for i in range(1,113) for j in range(i,113)
            if i==j or i not in G or j not in G]:
        count+=1
        pair,d=a.controller(14,word,0,lambda l,r:(i<=r if l==1 else j>=l))
        assert pair==((i,j) if j else ()) and d<=14
    print('PASS report',word,count,'possible miss labels, including empty')
for w,D in enumerate([[96,97,81,82],[96,97,81,82,1],[96,97,81,82,1,4],[],[96,97]]):
    assert a.encode(D,14)==w
    for S in [{1,81},{96,97},{1,112},{96},set(),set(range(10,81))]:check(set(D),S,14)
for word in (5,6,7):
    try:a.controller(14,word,0,lambda *_:False)
    except ValueError:pass
    else:raise AssertionError(word)
print('PASS all five messages reached, all unused three-bit words rejected')
