"""Independent message and scan interface tests. Run python -IB test31.py."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank31 import installed,triples,groups,encode,controller,simulate
from itertools import combinations
from math import comb
from band import Bank

def check():
    assert len(installed)==31 and len(set.union(*(set(s) for s in [*groups,*triples])))==30
    choices=[0]*5
    for f in range(7):
        for D in combinations(sorted(installed),f):
            w=encode(D)
            choices[w]+=1
            if w<3:assert set(D).isdisjoint(triples[w])
            else:assert len(set(D).intersection(groups[w-3]))<=1
    print('Failure sets',sum(choices),'reports',choices)
    assert min(choices)>0 and sum(choices)==sum(comb(31,i) for i in range(7))
    labels=[(i,j) for i in range(1,113) for j in range(i,113)]+[()]
    count=[0]*5
    maxdepth=0
    for w in range(5):
        for output in labels:
            for hit in [True,False]:
                if hit:
                    if not output or not any(output[0]<=k<=output[1] for k in installed):continue
                elif w<3:
                    if set(output)&set(triples[w]):continue
                elif len(set(output)&set(groups[w-3]))>1:continue
                def scan(a,b):
                    assert 1<=a<=b<=112 and (a==1 or b==112)
                    return any(a<=x<=b for x in output)
                value,calls=controller(w,hit,scan)
                assert value==output and calls<=14
                maxdepth=max(maxdepth,calls)
                count[w]+=1
    print('Reader cases',sum(count),'by report',count,'maximum readings',maxdepth)
    for active in [[],[14],[14,106],[14,92,106]]:
        w,h,r,n,_=simulate([81,82,86,87,94,106],active)
        print('Trace',w,h,r,n)
    assert 83 not in installed and len(installed) == 31
    b=Bank(110,14)
    assert b.decision(b.all,13)==-2
    print('PASS full 110-site triangle including empty cannot use 13 cuts')

if __name__=='__main__':check()
