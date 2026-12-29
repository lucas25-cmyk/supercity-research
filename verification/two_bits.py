"""Run the exact diagnostic protocol for the 112-site Supercity bank.

Usage: python3 -IB two_bits.py --failed 81 82 83 89 91 104 --active 81 44 104
Hardware interface: send encode(failed) and the initial OR to read().
The scan function receives closed 1-based intervals that touch an end.
"""
from pathlib import Path
import argparse,json
from functools import lru_cache
base=Path(__file__).resolve().parent
C=frozenset((*range(1,10),*range(81,113)))
E=tuple(frozenset(map(tuple,g)) for g in json.loads((base/'four.json').read_text()))
cert=json.loads((base/'fourTrees.json').read_text())

def encode(failed):
    d=set(failed)
    if any(type(i)!=int for i in d) or not d<=C or len(d)>6:
        raise ValueError("up to six different installed contacts may fail")
    for w,row in enumerate(E):
        if all(a not in d or b not in d for a,b in row):
            return w
    raise RuntimeError("inconsistent graph certificate")

def labels(key):
    for a in range(1,113):
        for b in range(a,113):
            if ((a<=9 or b>=81) if key=='hit' else (a,b) not in E[int(key)]):
                yield (a,b)
    if key!='hit':
        yield ()

@lru_cache(maxsize=5)
def tree(key):
    def build(node,S,depth):
        if not node:
            if len(S)!=1:raise ValueError("leaf does not determine the answer")
            return S[0]
        if not 1<=node<=len(cert['pool']) or depth==13:raise ValueError("bad tree")
        dim,k,yes,no=cert['pool'][node-1]
        if dim not in (0,1) or not 1<=k<=112:raise ValueError("bad cut")
        lo,hi=(113-k,112) if dim else (1,k)
        L=[];R=[]
        for pair in S:
            (L if pair and pair[0]<=hi and pair[1]>=lo else R).append(pair)
        return lo,hi,build(yes,L,depth+1),build(no,R,depth+1)
    return build(cert['roots'][key],list(labels(key)),0)

def read(word,initial,scan):
    if type(word)!=int or not 0<=word<4 or initial not in (0,1):
        raise ValueError("expected a two-bit report and a binary response")
    t=tree('hit' if initial else str(word))
    while len(t)==4:
        lo,hi,left,right=t
        bit=scan(lo,hi)
        if bit not in (0,1):raise ValueError("expected a binary response")
        t=left if bit else right
    return t

def simulate(failed,active):
    failed=set(failed);active=set(active)
    if any(type(i)!=int or not 1<=i<=112 for i in active):raise ValueError("site outside bank")
    w=encode(failed)
    bit=int(bool(active & (C-failed)))
    scans=[]
    def ask(a,b):
        ans=int(any(a<=i<=b for i in active))
        scans.append([a,b,ans])
        return ans
    result=read(w,bit,ask)
    return dict(report=f'{w:02b}',initial=bit,scans=scans,answer=result,readings=1+len(scans))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--failed',type=int,nargs='*',default=[81,82,83,89,91,104])
    p.add_argument('--active',type=int,nargs='*',default=[81,44,104])
    args=p.parse_args()
    print(json.dumps(simulate(args.failed,args.active)))
