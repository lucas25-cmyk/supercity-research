"""Independent replay of the printed decision tree and exhaustive optimization at size 14."""
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from suite51 import realize,answer
LEVELS="""
50
21 80
06 33 04 A0
02 10 04 40 61 06 90 B0
20 10 0A 09 30 08 07 06 01 70 05 60 03 02 02 C0
10 30 04 04 08 0C 07 0B 02 40 06 0A 05 09 04 08 60 02 02 02 60 60 07 70 01 04 01 03 01 03 01 D0
01 01 -- 40 03 05 03 05 07 09 0B 0D -- 08 0A 0C -- 03 02 02 05 07 09 0B 04 06 08 0A -- 05 07 09 -- 70 -- 03 -- 03 -- 03 -- 70 -- 70 -- 08 07 -- -- 02 -- 05 -- -- -- 04 -- -- -- -- -- 02 01 01
""".strip().splitlines()
def levels():
    t=[]
    for d,s in enumerate(LEVELS):
        row=[None if k=='--' else tuple(int(c,16) for c in k) for k in s.split()]
        assert len(row)==1<<d
        t.append(row)
    return t
def pairs(a):
    return [(a,a)]+[(x,y) for x in range(a) for y in range(a-x)]
def seek(a,both):
    states=pairs(a)
    tests={sum(1<<i for i,(x,y) in enumerate(states) if x<p or y<q)
           for p in range(a+1) for q in range(a+1-p) if p+q and (both or p*q==0)}
    @lru_cache(None)
    def solve(S,d):
        if S.bit_count()<=1:return True
        if S.bit_count()>1<<d:return False
        for X in tests:
            Y=S&X;N=S^Y
            if Y and N and solve(Y,d-1) and solve(N,d-1):return True
        return False
    return next(d for d in range(11) if solve((1<<len(states))-1,d))
def run():
    t=levels()
    for r in (1,2,4,8,16):
        a=14*r
        def trace(x,y,S=None):
            seq=''
            for row in t:
                z=row[int(seq or '0',2)]
                if z is None:break
                p,q=[k*r for k in z]
                assert 0<p+q<=a
                hit=x<p or y<q
                if S is not None:
                    v,u=(a+1-q if q else 1,p or a)
                    w=realize(a,a+1,v,u)
                    assert int(w[0]>0)+w[1]<=2
                    assert answer(a,a+1,*w,S)==hit
                seq+='0' if hit else '1'
            return seq
        leaves={}
        for x,y in pairs(a):
            leaf=trace(x,y)
            assert leaves.setdefault(leaf,(x//r,y//r))==(x//r,y//r)
        assert len(leaves)==len(set(leaves.values()))==106
        assert sum(len(z)==6 for z in leaves)==22
        if r==1:
            for b in range(1<<a):
                S=[j+1 for j in range(a) if b>>j&1]
                x,y=(min(S)-1,a-max(S)) if S else (a,a)
                assert leaves[trace(x,y,S)]==(x,y)
            print('PASS direct context replay of all 16384 supports, 22 early and 84 final leaves')
        print('PASS',a,len(pairs(a)),'summaries, 106 blocks')
    for a in (10,14):
        ds=[seek(a,w) for w in [False,True]]
        print('Exact search',a,ds,flush=True)
        assert ds==([7,7] if a==10 else [8,7])
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    run()
