"""Five diagnostic words on 25 contacts. All positions are one based."""
from pathlib import Path
from functools import lru_cache
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from fixture25 import sites as installed, singles, holes, keep
from switch import templates

def encode(faults):
    d=set(faults)
    if not d<=installed or len(d)>6:raise ValueError('at most six installed failures')
    return next(w for w in (3,4,0,1,2) if d.isdisjoint(singles[w])
        and not any(i in d and j in d for i,j in holes[w]))

@lru_cache(None)
def gettree(w):
    n=112
    filename="patch25.json"
    key=str(w)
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
        if keep(w,i,j)]+[(n+1,0)],13)

def controller(word,initial,scan):
    if word not in range(5):raise ValueError('unknown report')
    exclude=()
    order=[i for i in range(1,113) if i not in exclude]
    tree=templates(112)[1] if initial else gettree(word)
    calls=1
    while tree[0]!='answer':
        direction,k,u,v=tree
        cut=order[min(k,len(order))-1]
        bit=scan(1,cut) if direction=='prefix' else scan(cut,112)
        tree=u if bit else v
        calls+=1
    return tuple(order[i-1] for i in tree[1]),calls

def simulate(failures,active):
    f=set(failures)
    active=set(active)
    if not active<=set(range(1,113)):raise ValueError('site out of range')
    word=encode(f)
    initial=bool((installed-f)&active)
    steps=[]
    def scan(i,j):
        assert 1<=i<=j<=112 and (i==1 or j==112)
        bit=any(i<=a<=j for a in active)
        steps.append((i,j,int(bit)))
        return bit
    result,n=controller(word,initial,scan)
    assert result==((min(active),max(active)) if active else ()) and n<=14
    return word,int(initial),result,n,steps

if __name__=='__main__':
    print('installed',sorted(installed))
    print(simulate([1,2,87,88,82,83],[14,48,106]))

