"""Check a proposed four-report protocol. Use Python 3.10+ with assertions enabled.
Input is a JSON array of four edge lists using 1-based sites, e.g. [[ [1,81] ], ...].
No assumption about which graph is isolated, or which contacts it uses.
"""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from make_proof import Cert
from itertools import combinations
contacts=set(range(1,10))|set(range(81,113))
def normalize(rows):
    if type(rows)!=list or len(rows)!=4:raise ValueError('expected four lists')
    graphs=[]
    for row in rows:
        if type(row)!=list or not row:raise ValueError('empty or malformed list')
        g=set()
        for pair in row:
            if type(pair)!=list or len(pair)!=2 or any(type(i)!=int or i not in contacts for i in pair):
                raise ValueError('invalid installed pair')
            a,b=sorted(pair)
            if a==b or (a,b) in g:raise ValueError('loop or repeated entry')
            g.add((a,b))
        graphs.append(g)
    return graphs

def bad_union(graphs):
    # A negative result comes with concrete failures. Enumerate reachable
    # unions of up to six vertices. Supersets of any retained set are redundant.
    def small_first(g):return len(g)
    pool={frozenset()}
    for g in sorted(graphs,key=small_first):
        out=set()
        for u in pool:
            for a,b in g:
                v=u.union((a,b))
                if len(v)<=6:out.add(v)
        pool=out
        if not pool:break
    return min((sorted(u) for u in pool),key=len,default=None)

def check(rows):
    graphs=normalize(rows)
    # Check all local ways of saving two vertices before running geometry.
    supports=[{i for e in g for i in e} for g in graphs]
    for i,j in combinations(range(4),2):
        if graphs[i]&graphs[j]:raise ValueError('same edge in two words')
        k,l=sorted(set(range(4))-{i,j})
        if supports[i]&supports[j] and supports[k]&supports[l]:
            raise ValueError('two disjoint intersections')
        for k in set(range(4))-{i,j}:
            if supports[i]&supports[j]&supports[k]:raise ValueError('three memberships')
            for a,b in graphs[k]:
                if (a in supports[i] and b in supports[j]) or (b in supports[i] and a in supports[j]):
                    raise ValueError('edge connecting different supports')
    for index,g in enumerate(graphs):
        c=Cert(112,13)
        region=sum(1<<k for k,e in enumerate(c.b.pts) if e not in g)
        if c.b.decision(region,13)==-2:raise ValueError('no depth-13 tree for word '+str(index))
        c.claim('tree',region,True)
        seen=set()
        for x,y in [(i-1,112-j)for i in range(1,113) for j in range(i,113) if (i,j)not in g]+[(112,112)]:
            k=c.roots['tree'];path=[]
            while k:
                a,t,l,r=c.pool[k-1]
                if a not in (0,1) or not 1<=t<=112 or len(path)>=13:raise ValueError('invalid cut')
                low=(x,y)[a]<t
                path.append(low)
                k=l if low else r
            if tuple(path)in seen:raise ValueError('leaf collision')
            seen.add(tuple(path))
        if len(seen)!=6329-len(g):raise ValueError('missing label')
        print('PASS word',index,'labels',len(seen))
        c.b.decision.cache_clear()
    print('PASS all four words. Use the common full hit tree.')

if __name__=='__main__':
    if len(sys.argv)!=2:sys.exit('Use python -IB check_four.py file.json or --test')
    if sys.argv[1]=='--test':
        a=[[[1,2],[3,4]],[[2,5],[6,7]],[[3,8],[7,9]],[[81,82]]]
        assert bad_union(normalize(a)) is None
        b=[[[1,2]],[[1,3]],[[4,5]],[[4,6]]]
        assert bad_union(normalize(b))==[1,2,3,4,5,6]
        for data,reason in [(b,'two disjoint intersections'),(a,'no depth-13 tree for word 0')]:
            try:check(data)
            except ValueError as e:assert str(e)==reason,e
            else:raise AssertionError('accepted a negative control')
            print('PASS rejected',reason)
    else:check(json.loads(Path(sys.argv[1]).read_text()))
