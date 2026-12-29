"""Test the surviving support pairs. The solver may suggest a positive assignment.
Every rejection is checked independently by replaying reverse unit propagation.
Run this after transfer_batch.cpp. Needs the python-sat library.
"""
import itertools as it
import struct
from collections import Counter
from pysat.solvers import Solver

def read(fp):
    root,n=struct.unpack('II',fp.read(8))
    blocks=list(struct.iter_unpack('III',fp.read(12*n)))
    assert len(blocks)==n and (2<=root<=n+1 or root==n==0)
    return root,blocks

def encode(systems,indices):
    clauses=[]
    edge_maps=[]
    nextvar=0
    for index in indices:
        root,nodes=systems[index]
        assert root
        refs=[0,0]
        names={}
        for op,a,b in nodes:
            if op==0:
                assert a&b==0 and a.bit_count()==b.bit_count()==1
                if (a|b) not in names:
                    nextvar+=1
                    names[a|b]=nextvar
                refs.append(names[a|b])
            else:
                x,y=refs[a],refs[b]
                assert x and y and op in (1,2)
                nextvar+=1
                refs.append(nextvar)
                if op==1:clauses.extend([[-nextvar,x],[-nextvar,y]])
                else:clauses.append([-nextvar,x,y])
        clauses.append([refs[root]])
        edge_maps.append(names)
    for a,b in it.combinations(edge_maps,2):
        for key in sorted(a.keys() & b.keys()):
            clauses.append([-a[key],-b[key]])
    return clauses,edge_maps

def rup(clauses,proof):
    """Keep all lemmas even if the producing solver later deletes them.
    For each new clause check that falsifying it yields a unit conflict.
    MiniSat runs propagation only. It does not solve the instances.
    """
    with Solver(name='m22',bootstrap_with=clauses) as audit:
        for item in proof:
            if item.startswith('d'):continue
            c=list(map(int,item.split()))
            assert c.pop()==0
            ok,_=audit.propagate(assumptions=[-v for v in c])
            assert not ok,('non-RUP step',c)
            if not c:return
            audit.add_clause(c)
        assert not audit.propagate()[0], 'missing contradiction'

def verify(systems,x,y):
    assert not x&y and x.bit_count()==y.bit_count()==10
    assert all(root for root,g in systems)
    clauses,edges=encode(systems,[0,1,2,2])
    with Solver(name='g4',bootstrap_with=clauses,with_proof=True) as s:
        assert not s.solve(), ('compatible assignment',x,y)
        rup(clauses,s.get_proof())
        return 'disjointness'

if __name__=='__main__':
    assert __debug__
    fs=[open('batch'+str(i),'rb') for i in range(3)]
    counts=Counter()
    pairs=set()
    for line in open('prresult'):
        x,y,*_=map(int,line.split())
        assert x<y and (x,y) not in pairs
        pairs.add((x,y))
        counts[verify([read(f) for f in fs],x,y)]+=1
        if len(pairs)%50==0:print(len(pairs),counts,flush=True)
    assert len(pairs)==1082 and all(not f.read(1) for f in fs)
    print('Checked 1082 pairs',counts)

