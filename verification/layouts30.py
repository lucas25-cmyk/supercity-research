"""Classify five-promise 29-site layouts using the right-clique table."""
from math import comb
from itertools import combinations
from pathlib import Path
import sys

def catalogue(path):
    masks=list(map(int,Path(path).read_text().split()))
    assert len(masks)==len(set(masks))==9579
    assert all(0<s<2**25 and s.bit_count()==10 for s in masks)
    pairs={};n=0
    for i,a in enumerate(masks):
        for b in masks[:i]:
            if not a&b:
                n+=1
                pairs.setdefault(a|b,(a,b))
    assert n==13824
    return pairs

def shadows(pairs):
    row=set(pairs)
    for k in range(20,26):
        yield k,len(row)
        row={s|(1<<i) for s in row for i in range(25) if not (s>>i&1)}

def counts(pairs):
    print('Core size, eligible core sets, minimum layouts, exact five-message inventories')
    a=b=0
    for k,h in shadows(pairs):
        m=h*comb(16,29-k)
        z=h*sum(comb(7,i)*comb(9,j) for i in range(8) for j in range(10)
                if k+i<=30 and 29<=k+i+j)
        print(k,h,m,z)
        a+=m
        b+=z
    print('Totals',a,b)
    return a,b

if __name__=='__main__':counts(catalogue(sys.argv[1]))
