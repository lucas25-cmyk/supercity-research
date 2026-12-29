"""Independent bit-set reconstruction, cell-by-cell leaf replay and attacks."""
import sys, json
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from make_proof import Cert
data=json.loads((root/'trade.json').read_text())
contacts=set(range(1,10))|set(range(81,113))
assert len(data)==4
for edges,(nr,nc) in zip(data,[(0,108),(2,68),(8,34),(24,0)]):
    E={tuple(e) for e in edges}
    assert len(E)==len(edges)==nr+nc
    assert all(i in contacts and j in contacts and i<j and j>=81 for i,j in E)
    assert sum(i>=81 for i,j in E)==nr
    if nr==2:
        assert E=={(i,j) for i in [1,2,7,8] for j in range(81,98)}|{(95,96),(96,97)}
    c=Cert(112,13)
    c.claim('w',sum(1<<i for i,p in enumerate(c.b.pts) if p not in E),True)
    def replay(x,y):
        t=c.roots['w']
        choices=[]
        while t:
            a,k,l,r=c.pool[t-1]
            assert a in [0,1] and 1<=k<=112 and len(choices)<13
            go=(x,y)[a]<k
            t=l if go else r
            choices.append(go)
        return tuple(choices)
    pts=[(i-1,112-j) for i in range(1,113) for j in range(i,113) if (i,j) not in E]+[(112,112)]
    traces=set(replay(*p) for p in pts)
    assert len(traces)==len(pts)==6329-len(E)
    assert max(map(len,traces))==13
    # A restored label collides with a retained one in this particular tree.
    assert all(replay(i-1,112-j) in traces for i,j in E)
    print('PASS right',nr,'cross',nc,'distinct',len(traces),'restorations colliding',len(E))
    c.b.decision.cache_clear()
# The bit-set solver must reject the dense 17-column cross pattern,
# even after granting every left-left deletion and one right edge.
bad={(i,j) for i in range(1,10) for j in [*range(i+1,10),*range(81,98)]}|{(95,96)}
c=Cert(112,13)
s=sum(1<<i for i,p in enumerate(c.b.pts) if p not in bad)
assert c.b.decision(s,13)==-2
print('PASS rejection of 17 cross columns and one right pair')

