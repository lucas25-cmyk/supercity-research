"""For each sample configuration exhaust the distinguishable answer classes."""
import sys,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from switch import ROWS,configure,templates,run
if not __debug__:raise RuntimeError("Enable assertions")
for n,(p,q,k,b) in ROWS.items():
    C,yes,no=templates(n)
    paths=0;peak=0
    assert configure(n,C[:b+1]) is None
    for t in range(b+1):
        D=set(C[:t])|set(C[len(C)-(b-t):])
        plan=configure(n,D)
        assert len(D)==b and set(plan[1])==set(C)-D
        assert plan[-2] is yes and plan[-1] is no
        P=set(plan[1])
        def test(S):
            def read(g):
                if isinstance(g,range):
                    assert len(g)>0 and g.step==1 and (g.start==1 or g.stop==n+1)
                    assert 1<=g.start and g.stop<=n+1
                else:assert set(g)==P
                return not S.isdisjoint(g)
            pair,work=run(plan,read)
            assert pair==((min(S),max(S)) if S else ())
            return work
        paths+=1;peak=max(peak,test(set()))
        for i in range(1,n+1):
            for j in range(i,n+1):
                S={i,j}
                paths+=1;peak=max(peak,test(S))
                if S.isdisjoint(P):
                    z=next((p for p in P if i<p<j),None)
                    if z:
                        peak=max(peak,test(S|{z}));paths+=1
    assert peak==(11 if n<=57 else 13)
    print(f'PASS n={n} logical layouts={math.comb(k+b,k)} sample layouts={b+1} answer paths={paths} peak={peak}')
