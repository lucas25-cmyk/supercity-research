"""All faults and all report/bit/endpoint triples, checked separately."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank26 import installed, encode, controller, simulate, holes, singles, keep
from itertools import combinations, product
from math import comb

def run():
    assert __debug__ and len(installed)==26
    marks=[[set(e) for e in q]+[{i} for i in s] for q,s in zip(holes,singles)]
    for g in marks:
        assert all(e<=installed for e in g)
    for ix in [(0,1,3),(2,4)]:
        products=[len(set.union(*x)) for x in product(*(marks[j] for j in ix))]
        print('reports',ix,'choices',len(products),'minimum',min(products))
        assert min(products)==len(ix)+1
    assert not set.union(*marks[0],*marks[1],*marks[3]) & set.union(*marks[2],*marks[4])
    choices=[0]*5
    for n in range(7):
        for d in combinations(sorted(installed),n):
            w=encode(d)
            assert not any(e<=set(d) for e in marks[w])
            choices[w]+=1
    print('Failure sets',sum(choices),'by report',choices)
    assert min(choices) and sum(choices)==sum(comb(26,n) for n in range(7))
    maxdepth=0
    cases=[0]*5
    labels=[(i,j) for i in range(1,113) for j in range(i,113)]+[()]
    for w,req in enumerate(marks):
        for output in labels:
            for hit in (0,1):
                if hit:
                    if not output or not any(output[0]<=k<=output[1] for k in installed):continue
                else:
                    ok=not any(e<=set(output) for e in req)
                    assert ok==keep(w,*(output or (113,0)))
                    if not ok:continue
                def scan(a,b):
                    assert 1<=a<=b<=112 and (a==1 or b==112)
                    return any(a<=x<=b for x in output)
                v,c=controller(w,hit,scan)
                assert v==output and c<=14
                cases[w]+=1
                maxdepth=max(c,maxdepth)
    print('Reader cases',sum(cases),'by report',cases,'maximum readings',maxdepth)
    for d,active in [([1,3,85,87,81,83],[14,106]),([1,3,85,87,81,83],[14,92,106]),([91,92],[91,92]),([],[])]:
        print('Example',d,active,simulate(d,active)[:4])
    print('PASS')
if __name__=='__main__':run()
