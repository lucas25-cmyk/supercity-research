"""Check the four capacity and five reserve certificates using only Python's standard library.
No imports from a solver. Use python -IB check_proof.py. Assertions must be enabled.
Points count empty positions from the two ends. The empty output is (n,n).
"""
import json,sys
from pathlib import Path
from functools import lru_cache

def check(data,n,h,m,limits,extra=None):
    table=data['pool']; bodies=data['roots']; used=set()
    grid=[(x,y) for x in range(n) for y in range(n-x)]+[(n,n)]
    def points(fn):return sum(1<<i for i,z in enumerate(grid) if fn(*z))
    axes=[[points(lambda x,y:(x,y)[axis]<k) for k in range(n+2)] for axis in (0,1)]
    def node(index,arity):
        assert type(index)==int and 0<index<=len(table)
        row=table[index-1]
        assert len(row)==arity and all(type(v)==int for v in row)
        return row
    @lru_cache(None)
    def yes(index,d,S):
        if index==0:
            assert S.bit_count()<=1
            return
        assert d>0
        axis,k,u,v=node(index,4)
        assert axis in (0,1) and 1<=k<=n
        left=S&axes[axis][k]
        yes(u,d-1,left)
        yes(v,d-1,S^left)
    @lru_cache(140000)
    def no(index,d,S):
        if index==0:
            assert S.bit_count()>2**d
            return
        assert d>0
        row=node(index,6)
        for a in (0,1):
            t,u,v=row[3*a:3*a+3]
            assert 1<=t<=n+1
            # At a cutoff k, k>=t contains the first set on the low branch.
            # Otherwise the high branch contains the second set.
            no(u,d-1,S&axes[a][t])
            no(v,d-1,S&~axes[a][t-1])
    def claim(name,fn,S):
        used.add(name)
        fn(bodies[name],h,S)
    if extra is not None:
        # m and m+1 are independently verified by the four boundary checks.
        # Work in zero-based site labels. Neither reflection is skipped.
        p,q,b=extra
        k=n-m
        assert p+q==k+b and p+q<=n
        claim('wire',yes,points(lambda x,y:x<p or y<q))
        claim('miss',yes,points(lambda x,y:y>=n-m))
        if n==113:
            # Sites 6..32 and 105..113 in one-based notation.
            claim('oneSided',yes,points(lambda x,y:(x<=31 and n-1-y>=5) or y<9))
            assert 32-5+9==k
        denied=set(range((b+2)//2)) | set(range(n-(b+1)//2,n))
        assert len(denied)==b+1
        delta=2**h-sum(range(m+1,n+1))
        assert 0<=4*delta<m*m
        rejects=0
        for length in range(m//2+1,m+1):
            if length*(m-length)>delta:continue
            for start in range(n-length+1):
                stop=start+length
                must={start-1,stop} & set(range(n))
                free=set(range(n))-set(range(start,stop))-denied
                if not must<=free or len(free)<k:continue
                prefix=[0]
                for i in range(n):prefix.append(prefix[-1]+int(i in free))
                def core(x,y):
                    if x+y>=n:return False
                    if any(x<=j<n-y for j in must):return True
                    return prefix[n-y]-prefix[x]>len(free)-k
                claim(f'{m-length}-{start}',no,points(core))
                rejects+=1
        assert set(bodies)==used
        print(f'PASS n={n} D={h+1} k={k} tolerance={b} obstruction={sorted(i+1 for i in denied)} cores={rejects} nodes={len(table)}')
        yes.cache_clear();no.cache_clear()
        return
    # All outputs from the first m positions, embedded in the n-point system.
    claim('miss'+str(m),yes,points(lambda x,y:y>=n-m))
    claim('miss'+str(m+1),no,points(lambda x,y:y>=n-m-1))
    k=n-m
    slack=(1<<h)-sum(range(m+1,n+1))
    assert 0<=4*slack<m*m
    rejected=0; skipped=[]
    # Let s be the number of holes outside the unique largest gap.
    for s in range((m+1)//2):
        if s*(m-s)>slack: continue
        for left in range(k+s+1):
            right=k+s-left
            if right<left:continue   # coordinate exchange
            if limits and left<=limits[0] and right<=limits[1]:
                skipped.append((s,left,right));continue
            def required(x,y):
                if x+y>=n:return False
                if x>=left and y>=right:return False
                # The endpoint interval meets more than s sites outside the gap,
                # or contains a mandatory site adjacent to it.
                i,j=x,n-1-y
                overlap=max(0,min(j+1,left)-i)+max(0,j+1-max(n-right,i))
                return overlap>s or i<=left-1<=j or i<=n-right<=j
            claim(f'core{s}-{left}',no,points(required))
            rejected+=1
    if limits:
        a,b=limits
        assert a+b==k+1 and 2*b<n and 2*a<k
        assert sorted(skipped)==[(0,a-1,b),(0,a,b-1),(1,a,b)]
        E=set(range(a))|set(range(n-b,n))
        def hit(P):return points(lambda x,y:any(x<=p<n-y for p in P))
        if n==57:
            claim('envelope',yes,hit(E))
            totals=(2*(k+1),2)
        else:
            assert n==116
            for z in E:
                claim('delete'+str(z+1),yes if z+1==a else no,hit(E-{z}))
            totals=(2,0)
    else:totals=(0,0)
    assert used==set(bodies)
    print(f'PASS n={n} D={h+1} m={m} k={k} rejected cores={rejected} valid k,k+1 counts={totals} proof nodes={len(table)}')
    yes.cache_clear();no.cache_clear()
def main(path):
    if not __debug__:raise RuntimeError("Assertions disabled")
    data=json.loads(path.read_text())
    for n,h,m,limits in [(57,10,38,(4,16)),(58,10,38,None),(116,12,77,(8,32)),(117,12,77,None)]:
        check(data[str(n)],n,h,m,limits)
    more=json.loads(path.with_name('reserve.json').read_text())
    for n,h,m,test in [(56,10,38,(4,16,2)),(112,12,77,(9,32,6)),(113,12,77,(8,32,4)),
                       (114,12,77,(8,32,3)),(115,12,77,(8,32,2))]:
        check(more[str(n)],n,h,m,None,test)
if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('proofs.json'))
