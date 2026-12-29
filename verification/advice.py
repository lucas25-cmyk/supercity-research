"""Optimal fixed-length failure report at 13 reads and two time/communication alternatives.
Controller inputs: one report, a bit from the physical gate, and a one-bit scan callback.
Zero-based codewords. One-based physical sites. Python 3.10+, no external packages.
"""
import sys,json,argparse
from pathlib import Path
from functools import lru_cache
from math import comb
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from switch import templates

N=112
C=tuple(range(1,10))+tuple(range(81,113))
choices=comb(len(C),6)
triples=[C[i:i+3] for i in range(0,9,3)]
groups=[tuple(range(96,106)),tuple(i for i in range(81,113) if not 96<=i<=105)]

def rank6(F):
    """Colexicographic rank of six contacts."""
    if len(F)!=6 or len(set(F))!=6 or not set(F)<=set(C):raise ValueError('six distinct contacts')
    return sum(comb(C.index(c),i) for i,c in enumerate(sorted(F),1))

def unrank6(word):
    if type(word)!=int or not 0<=word<choices:raise ValueError('bad report')
    k=len(C)-1;F=[]
    for i in range(6,0,-1):
        while comb(k,i)>word:k-=1
        F.append(C[k]);word-=comb(k,i);k-=1
    return tuple(reversed(F))

def encode(D,deadline):
    """Diagnostic encoder sees only the unavailable contacts, never the active sites."""
    off=set(D)
    if any(type(i)!=int for i in off) or not off<=set(C) or len(off)>6:raise ValueError('up to six installed contacts')
    if deadline==13:
        padding=sorted(set(C)-off)[:6-len(off)]
        return rank6(off|set(padding))
    if deadline==14:
        for i,G in enumerate(groups,3):
            if len(off.intersection(G))<=1:return i
        return next(i for i,T in enumerate(triples) if off.isdisjoint(T))
    if deadline==15:return 0
    raise ValueError('use 13, 14 or 15 responses')

@lru_cache(None)
def template109():
    return reconstruct(109,'tree109.json','109',())

@lru_cache(None)
def group_tree(i):
    return reconstruct(112,'groups.json','AB'[i],groups[i])

def reconstruct(n,filename,key,G):
    d=json.loads((here/filename).read_text())
    def build(root,S,h):
        if len(S)==1:
            i,j=S[0]
            return ('answer',(i,j) if j else ())
        if not root or not S or h<=0:raise ValueError('invalid certificate')
        axis,t,y,z=d['pool'][root-1]
        lo=[];hi=[]
        for i,j in S:
            (lo if (n-j if axis else i-1)<t else hi).append((i,j))
        if not 1<=t<=n or axis not in (0,1) or not lo or not hi:raise ValueError('bad cutoff')
        return ('suffix' if axis else 'prefix',n+1-t if axis else t,build(y,lo,h-1),build(z,hi,h-1))
    return build(d['roots'][key],[(i,j) for i in range(1,n+1) for j in range(i,n+1)
        if i==j or i not in G or j not in G]+[(n+1,0)],13)

def controller(deadline,word,first,scan):
    """scan(lo,hi) returns the OR on a closed physical interval including an end.
    first is a bit. Neither D nor the true snapshot is available here.
    """
    if type(word)!=int:raise ValueError('integer report expected')
    calls=1
    if deadline==15:
        if word!=0:raise ValueError('no report')
        xy=[]
        for axis in (0,1):
            a,b=0,N
            while a<b:
                t=(a+b)//2+1
                bit=scan(N+1-t,N) if axis else scan(1,t)
                calls+=1
                if bit:b=t-1
                else:a=t
            xy.append(a)
        return (() if xy[0]==N else (xy[0]+1,N-xy[1])),calls
    if deadline==13:
        safe=set(C)-set(unrank6(word))
    elif deadline==14 and word in range(5):
        safe=set(triples[word]) if word<3 else set()
    else:raise ValueError('unknown protocol or report')
    T=[x for x in range(1,N+1) if x not in safe]
    _,hit,miss=templates(N)
    tree=hit if first else (miss if deadline==13 else template109() if word<3 else group_tree(word-3))
    while tree[0]!='answer':
        tag,r,u,v=tree
        cut=r if first else T[min(r,len(T))-1]
        bit=scan(1,cut) if tag=='prefix' else scan(cut,N)
        tree=u if bit else v
        calls+=1
    return (tree[1] if first else tuple(T[j-1] for j in tree[1])),calls

def simulate(D,S,d):
    D=set(D);S=set(S)
    if any(type(i)!=int or not 1<=i<=112 for i in S):raise ValueError('alarm outside bank')
    report=encode(D,d)
    hit=bool((set(C)-D)&S)
    transcript=[]
    def read(i,j):
        if not 1<=i<=j<=N or not (i==1 or j==N):raise ValueError('bad physical query')
        bit=any(i<=x<=j for x in S)
        transcript.append((i,j,int(bit)))
        return bit
    result,calls=controller(d,report,hit,read)
    return dict(deadline=d,report=report,bits={13:23,14:3,15:0}[d],first=int(hit),
                scans=transcript,endpoints=result,reads=calls)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--disabled',nargs='*',type=int,default=[1,2,3,4,110,111])
    p.add_argument('--active',nargs='*',type=int,default=[1,77,110])
    args=p.parse_args()
    for d in (13,14,15):print(json.dumps(simulate(args.disabled,args.active,d)))
