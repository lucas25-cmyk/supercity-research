"""Two reusable trees for a fixed minimum inventory. No layout catalogue is materialized.
First contacts may be unavailable, but all later prefix/suffix scans are exact.
"""
from pathlib import Path
from functools import lru_cache
import argparse,json
# length -> prefix inventory, suffix inventory, minimum selected, maximum denied
ROWS={56:(4,16,18,2),57:(4,16,19,1),112:(9,32,35,6),113:(8,32,36,4),
      114:(8,32,37,3),115:(8,32,38,2),116:(7,32,39,0)}

@lru_cache(None)
def templates(n):
    p,q,k,b=ROWS[n]
    C=tuple(range(1,p+1))+tuple(range(n-q+1,n+1))
    boundary=n in (57,116)
    record=json.loads(Path(__file__).with_name('proofs.json' if boundary else 'reserve.json').read_text())[str(n)]
    roots=record['roots']
    def tree(hit):
        if boundary:
            root=roots[('envelope' if n==57 else 'delete8') if hit else 'miss'+str(n-k)]
        else:root=roots['wire' if hit else 'miss']
        # x,y count vacant sites in the original or left-justified miss coordinates.
        if hit:S=[(i,j) for i in range(1,n+1) for j in range(i,n+1) if i<=p or j>n-q]
        else:S=[(i,j) for i in range(1,n-k+1) for j in range(i,n-k+1)]+[(n+1,0)]
        def rec(index,labels):
            if len(labels)==1:
                i,j=labels[0]
                return ('answer',() if j==0 else (i,j))
            if not index or not labels:raise ValueError('Inconsistent proof')
            axis,t,l,r=record['pool'][index-1]
            pos=[];neg=[]
            for i,j in labels:
                (pos if (n-j if axis else i-1)<t else neg).append((i,j))
            if not pos:return rec(r,neg)
            if not neg:return rec(l,pos)
            return ('suffix' if axis else 'prefix',n+1-t if axis else t,rec(l,pos),rec(r,neg))
        return rec(root,S)
    return C,tree(True),tree(False)

def configure(n,disabled=(),prices=None):
    """Pick the cheapest k in this one installed inventory. Ties use smaller indices."""
    p,q,k,b=ROWS[n]
    C,yes,no=templates(n)
    off=set(disabled)
    if any(type(i)!=int or not 1<=i<=n for i in off):raise ValueError('Unexpected unavailable site')
    if prices is None:prices=[1]*n
    if len(prices)!=n or any(type(x)!=int or x<0 for x in prices):raise ValueError('Unexpected costs')
    candidates=sorted(set(C)-off,key=lambda i:(prices[i-1],i))
    if len(candidates)<k:return None
    chosen=tuple(sorted(candidates[:k]))
    chosen_set=set(chosen)
    complement=tuple(i for i in range(1,n+1) if i not in chosen_set)
    return n,chosen,complement,yes,no

def run(plan,read):
    n,P,T,yes,no=plan
    hit=read(P)
    tree=yes if hit else no
    reads=1
    while tree[0]!='answer':
        tag,r,u,v=tree
        # Select the r-th uncontacted position. The actual scan is contiguous.
        # A prefix past the final logical site still separates empty.
        cut=r if hit else T[min(r,len(T))-1]
        group=range(1,cut+1) if tag=='prefix' else range(cut,n+1)
        tree=u if read(group) else v
        reads+=1
    pair=tree[1]
    return (pair if hit else tuple(T[j-1] for j in pair)),reads

def demo(n,disabled,active):
    plan=configure(n,disabled)
    if plan is None:return {'available_in_this_inventory':False}
    if not set(active)<=set(range(1,n+1)):raise ValueError('Unexpected active site')
    transcript=[]
    def read(g):
        bit=not set(active).isdisjoint(g)
        transcript.append([list(g) if isinstance(g,tuple) else [g.start,g.stop-1],int(bit)])
        return bit
    pair,total=run(plan,read)
    return dict(endpoints=pair,reads=total,first_set_then_inclusive_intervals=transcript)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('n',type=int,choices=sorted(ROWS))
    cli.add_argument('--disabled',nargs='*',type=int,default=[])
    cli.add_argument('--alarms',nargs='*',type=int,default=[])
    a=cli.parse_args()
    print(json.dumps(demo(a.n,a.disabled,a.alarms)))
