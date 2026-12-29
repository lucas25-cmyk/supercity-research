"""Independent geometry and coverage check for each additional complementary mask.
Run python3 -IB cross4.py ./quick with the compiled quick.cpp executable.
"""
from pathlib import Path
import json,subprocess,sys,itertools
base=Path(__file__).resolve().parent
def verify(rows):
    assert len(rows)==4
    G=[set(map(tuple,r)) for r in rows]
    S=[set(itertools.chain.from_iterable(g)) for g in G]
    assert set.union(*S)==set(range(81,113)) and all(G)
    for i,j in itertools.combinations(range(4),2):
        assert not G[i]&G[j]
    assert all(not S[3]&B for B in S[:3])
    assert min(len(set(itertools.chain.from_iterable(v))) for v in itertools.product(*G[:3]))>=5
    assert all(81<=i<j<=112 for row in G for i,j in row)
    assert G[3]==set(itertools.combinations(sorted(S[3]),2))
    out=[[(i-1,112-j) for i in range(1,113) for j in range(i,113) if (i,j) not in g]+[(112,112)] for g in G]
    inp=''.join(str(len(row))+' '+' '.join(f'{i} {j}' for i,j in row)+'\n' for row in out)
    p=subprocess.run([sys.argv[1]],input=inp,text=True,stdout=subprocess.PIPE,check=True)
    def parse(points,depth):
        dim=next(tokens)
        if dim==-1:
            assert len(points)==1
            return
        t=next(tokens)
        assert dim in [0,1] and 1<=t<=112 and depth<13
        parse([q for q in points if q[dim]<t],depth+1)
        parse([q for q in points if q[dim]>=t],depth+1)
    for pts,line in zip(out,p.stdout.splitlines(),strict=True):
        tokens=map(int,line.split())
        parse(pts,0)
        assert next(tokens,None) is None
    return sum(1<<(j-81) for j in S[3])
seen=set()
for line in (base/'alternatives.jsonl').read_text().splitlines():
    mask=verify(json.loads(line))
    assert mask not in seen
    print(mask,flush=True)
    seen.add(mask)
assert 12255472 in seen
