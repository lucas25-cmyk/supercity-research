"""Independent checks of the forbidden-set argument, trees, and acceptance predicate.
Use python -IB challenge.py [diagram-file]. Optional diagram-file is support.cpp output.
No imports from the research solver.
"""
from pathlib import Path
import json,sys
from itertools import combinations,product
from random import Random
if not __debug__:raise RuntimeError('assertions required')
here=Path(__file__).resolve().parent
rights=set(range(81,113));A=set(range(96,106));B=rights-A
C=rights|set(range(1,10))
def independent_tree(file,key,m,S):
    data=json.loads((here/file).read_text())
    pts=[(i-1,m-j) for i in range(1,m+1) for j in range(i,m+1)
         if i==j or i not in S or j not in S]+[(m,m)]
    seen=set();peak=0
    for x,y in pts:
        node=data['roots'][key];path=''
        while node:
            assert len(path)<13 and 1<=node<=len(data['pool'])
            direction,k,l,r=data['pool'][node-1]
            assert direction in (0,1) and 1<=k<=m
            take=(x,y)[direction]<k
            path+='1' if take else '0'
            node=l if take else r
        assert path not in seen
        seen.add(path);peak=max(peak,len(path))
    print('PASS distinct transcripts',key,len(seen),'peak',peak)
independent_tree('tree109.json','109',109,set())
for key,S in zip('AB',[A,B]):independent_tree('groups.json',key,112,S)
# Check coverage directly on saturated faults. Any smaller fault pattern
# is contained in one of these and can only gain usable reports.
triples=[{i,i+1,i+2} for i in (1,4,7)]
cnt=[0]*6
for u in combinations(sorted(C),6):
    d=set(u)
    free=sum(d.isdisjoint(t) for t in triples)+(len(d&A)<2)+(len(d&B)<2)
    cnt[free]+=1
assert not cnt[0] and sum(cnt)==4496388 and cnt[1]>0
print('PASS count by number of usable reports 0..5',cnt)
blocked={1,4,7,96,97,81,82}
assert all(t&blocked for t in triples) and len(blocked&A)==len(blocked&B)==2
print('PASS seven failures can block all five reports')
# Forbidden colors on a simple graph. A selection has cost >=7 iff
# none of the three ways of saving two vertices occurs.
def check_graph(graphs):
    supports=[set().union(*g) for g in graphs]
    direct=min(len(set().union(*e)) for e in product(*graphs))
    ok=all(graphs[i].isdisjoint(graphs[j]) for i,j in combinations(range(4),2))
    ok &= not any(x&y&z for x,y,z in combinations(supports,3))
    ok &= not any(e&supports[j] and e&supports[k]
                  for i,g in enumerate(graphs) for e in g
                  for j,k in combinations(set(range(4))-{i},2))
    ok &= all(not (supports[0]&supports[i] and supports[j]&supports[k])
              for i,j,k in [(1,2,3),(2,1,3),(3,1,2)])
    assert (direct>=7)==ok
    return direct
def edges(*pairs):return {frozenset(p) for p in pairs}
# Genuine triangle of overlaps with cost 7. This disproves an argument
# from overlap alone. No claim of 13-scan feasibility for these graphs.
ex=[edges((0,1),(2,3)),edges((1,4),(5,6)),edges((2,7),(6,8)),edges((9,10))]
assert check_graph(ex)==7
print('PASS overlap-only counterexample has cost 7')
# Every four-pair choice up to relabeling is a restricted-growth
# string of length eight, with distinct ends in each of the four pairs.
def patterns(seq=()):
    if len(seq)==8:
        yield seq
        return
    for j in range(max(seq,default=-1)+2):
        if len(seq)%2 and j==seq[-1]:continue
        yield from patterns(seq+(j,))
n=good=0
for seq in patterns():
    n+=1
    good+=check_graph([edges(seq[i:i+2]) for i in range(0,8,2)])>=7
print('PASS exhaustive four-edge identifications',n,'cost at least seven',good)
rng=Random(5273);sample=list(combinations(range(18),2));z=0
for _ in range(20000):
    g=[edges(*rng.sample(sample,rng.randint(1,4))) for _ in range(4)]
    z+=check_graph(g)>=7
assert z and z<20000
print('PASS direct vs structural comparison on 20000 graph systems,',z,'meet cost 7')
if len(sys.argv)==1:sys.exit(0)
# Independent geometry. Test a specified set by bisection on the cuts.
from functools import cache
def direct(S):
    n=112
    pts={(i-1,n-j) for i in range(1,n+1) for j in range(i,n+1)
         if i==j or i not in S or j not in S}|{(n,n)}
    def size(a,b,c,d):
        return counts[b][d]+counts[a][c]-counts[a][d]-counts[b][c]
    counts=[[0]*114 for _ in range(114)]
    for i in range(113):
        for j in range(113):
            counts[i+1][j+1]=counts[i][j+1]+counts[i+1][j]-counts[i][j]+int((i,j) in pts)
    @cache
    def scan(a,b,c,d,h):
        total=size(a,b,c,d)
        if total<=1:return True
        if total>1<<h:return False
        while not size(a,a+1,c,d):a+=1
        while not size(a,b,c,c+1):c+=1
        while not size(b-1,b,c,d):b-=1
        while not size(a,b,d-1,d):d-=1
        if (b-a-1).bit_length()+(d-c-1).bit_length()<=h:return True
        lo,hi=a+1,b-1
        while lo<=hi:
            k=(lo+hi)//2
            if not scan(a,k,c,d,h-1):hi=k-1
            elif not scan(k,b,c,d,h-1):lo=k+1
            else:return True
        lo,hi=c+1,d-1
        while lo<=hi:
            k=(lo+hi)//2
            if not scan(a,b,c,k,h-1):hi=k-1
            elif not scan(a,b,k,d,h-1):lo=k+1
            else:return True
        return False
    result=scan(0,113,0,113,13)
    scan.cache_clear()
    return result
with open(sys.argv[1]) as f:
    root=int(f.readline())
    rows=[tuple(map(int,line.split())) for line in f]
def accepted(s):
    q=root
    while q>1:
        v,a,b=rows[q];q=b if v in s else a
    return bool(q)
for s in [A,A-{105},set(range(86,98)),set(range(81,93))]:
    assert direct(s|set(range(1,10)))==accepted(s)
    print('PASS independent search on',min(s),max(s),accepted(s),flush=True)
