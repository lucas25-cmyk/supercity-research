"""Five-word controller at the 29-contact design. Physical sites 1 through 112."""
from pathlib import Path
import sys
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
from advice import reconstruct,template109,triples,templates
groups=(tuple(range(85,91))+tuple(range(98,102)),
        tuple(range(81,84))+tuple(range(92,97))+(104,105))
installed=frozenset(range(1,10)).union(*groups)
assert len(installed)==29

@lru_cache(None)
def group_tree(i):
    return reconstruct(112,'thin.json','AB'[i],groups[i])

def encode(faults):
    D=set(faults)
    if not D<=installed or len(D)>6:raise ValueError('up to six installed failures')
    for i,g in enumerate(groups):
        if len(D.intersection(g))<=1:return i+3
    return next(i for i,g in enumerate(triples) if D.isdisjoint(g))

def controller(word,initial,scan):
    if word not in range(5):raise ValueError('unknown report')
    exclude=triples[word] if word<3 and not initial else ()
    order=[i for i in range(1,113) if i not in exclude]
    tree=templates(112)[1] if initial else (template109() if word<3 else group_tree(word-3))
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
    print(simulate([1,5,81,82,85,86],[14,48,106]))

