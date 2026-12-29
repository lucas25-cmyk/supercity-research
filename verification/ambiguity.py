"""Stress-test fixed sets of outputs allowing a spurious first hit.
One-based coordinates. The last point (n+1,0) is empty.
"""
from functools import lru_cache
from pathlib import Path
from itertools import combinations
from math import comb
from collections import Counter
import json

def search(row):
    n,h=row['n'],row['depth']-1
    U=[(i,j) for i in range(1,n+1) for j in range(i,n+1)]+[(n+1,0)]
    def bits(pred):return sum(1<<t for t,(i,j) in enumerate(U) if pred(i,j))
    controls=[bits(lambda i,j:i<=k) for k in range(1,n+1)]+[bits(lambda i,j:j>=k) for k in range(1,n+1)]
    @lru_cache(350000)
    def fit(T,h):
        if T.bit_count()<=1:return True
        if T.bit_count()>1<<h:return False
        cap=1<<(h-1)
        for c in controls:
            A=T&c; B=T^A
            if not A or not B or A.bit_count()>cap or B.bit_count()>cap:continue
            if fit(A,h-1) and fit(B,h-1):return True
        return False
    pools=row['masks']
    H=[bits(lambda i,j:any(i<=k<=j for k in P)) for P in pools]
    M=[bits(lambda i,j:i not in P and j not in P) for P in pools]
    assert all(fit(A,h) and fit(B,h) for A,B in zip(H,M))
    survivors=[tuple(i for i,A in enumerate(H) if fit(A|1<<k,h)) for k in range(len(U))]
    print(n,sorted(Counter(map(len,survivors)).items()),flush=True)
    e=U.index((10,11))
    if n==14:
        assert all(set(survivors[k])=={i for i,A in enumerate(H) if (A>>k)&1 or k==len(U)-1} for k in range(len(U)))
        return
    assert all(survivors)
    forcing=[U[k] for k,L in enumerate(survivors) if all(1 in pools[i] for i in L)]
    assert len(forcing)==35 and (10,11) in forcing
    assert len(survivors[e])==6
    print('Single faults forcing site 1',len(forcing),'survivors at (10,11)',len(survivors[e]))
    B=[(10,11),(10,13),(12,17),(14,15),(14,17),(14,19),(16,17),(8,13)]
    assert not any(fit(A|sum(1<<U.index(k) for k in B),h) for A in H)
    print('Blocked across all minimum layouts',B)
    # Spare first-stage layouts are not needed here.
    i=pools.index([1,2,3,4,5,6,7,8,28])
    A=H[i]
    cand=[a for a in range(len(U)) if not (A>>a)&1]
    assert len(cand)==191
    failure=[(10,11),(10,13),(10,19),(10,20)]
    assert not fit(A|sum(1<<U.index(k) for k in failure),h)
    print('Fixed layout',pools[i],'failure',failure,flush=True)
    count=0
    for a,b,c in combinations(cand,3):
        if not fit(A|(1<<a)|(1<<b)|(1<<c),h):
            raise AssertionError((U[a],U[b],U[c]))
        count+=1
    assert count==comb(191,3)
    print('PASS all',count,'triples including empty as an eligible output. Exact radius 3.')
if __name__=='__main__':
    for row in json.loads(Path(__file__).with_name('audit.json').read_text())['census']:
        search(row)
