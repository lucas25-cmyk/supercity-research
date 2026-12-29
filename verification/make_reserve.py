"""Prove tolerance to any b denied contacts, and failure on a specified b+1."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from make_proof import Cert,tri

def build(n,h,p,q,d):
    c=Cert(n,h)
    A=c.b
    k,m=A.k,A.m
    c.claim('wire',A.image([*range(1,p+1),*range(n-q+1,n+1)]),True)
    c.claim('miss',sum(1<<i for i,(x,y) in enumerate(A.pts) if y<=m),True)
    delta=(1<<h)-tri(n)+tri(m)
    D=set(range(1,1+(d+1)//2)) | set(range(n+1-d//2,n+1))
    for s in range(m//2+1):
        if s*(m-s)>delta:break
        for a in range(k+s+1):
            z=k+s-a
            adjacent={a,n+1-z}-{0,n+1}
            V=[i for i in range(1,n+1) if i not in D and (i<=a or i>n-z)]
            u=len(V)-k
            if u<0 or D&adjacent:continue
            core=A.image(adjacent)
            for i,j in zip(V,V[u:]):core|=A.hits[i]&A.hits[j]
            c.claim(f'{s}-{a}',core,False)
    if n==113:
        c.claim('oneSided',A.image([*range(6,33),*range(105,114)]),True)
    c.reject.cache_clear();A.decision.cache_clear()
    print(n,len(c.pool),len(c.roots)-2-int(n==113),file=sys.stderr,flush=True)
    return dict(pool=c.pool,roots=c.roots)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    print(json.dumps({row[0]:build(*row) for row in
                      [(56,10,4,16,3),(112,12,9,32,7),(113,12,8,32,5),(114,12,8,32,4),
                       (115,12,8,32,3)]},separators=(',',':')))
