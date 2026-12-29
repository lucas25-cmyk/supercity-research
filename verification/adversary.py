"""Independent absolute-coordinate minimax calculation. No Supercity imports.
Run with python -IB adversary.py. Both coordinates enumerate gaps from an end.
"""
import itertools,math,json
from pathlib import Path
from functools import lru_cache

def depth(points, profile=False):
    X=sorted(set(x for x,y in points))
    Y=sorted(set(y for x,y in points))
    m,n=len(X),len(Y)
    a=[[0]*(n+1) for _ in range(m+1)]
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            a[i+1][j+1]=a[i+1][j]+a[i][j+1]-a[i][j]+((x,y) in points)
    def size(i,j,k,l):
        return a[j][l]-a[j][k]-a[i][l]+a[i][k]
    @lru_cache(None)
    def go(i,j,k,l):
        t=size(i,j,k,l)
        if t<=1:return 0
        while size(i,i+1,k,l)==0:i+=1
        while size(j-1,j,k,l)==0:j-=1
        while size(i,j,k,k+1)==0:k+=1
        while size(i,j,l-1,l)==0:l-=1
        stop=(t-1).bit_length()
        best=t-1
        for z in sorted(range(i+1,j),key=lambda z:abs(2*size(i,z,k,l)-t)):
            left=go(i,z,k,l)
            if left+1<best:best=min(best,1+max(left,go(z,j,k,l)))
            if best==stop:return best
        for z in sorted(range(k+1,l),key=lambda z:abs(2*size(i,j,k,z)-t)):
            left=go(i,j,k,z)
            if left+1<best:best=min(best,1+max(left,go(i,j,z,l)))
            if best==stop:return best
        return best
    result=go(0,m,0,n)
    if profile:return result,[(z,go(0,z,0,n),go(z,m,0,n)) for z in range(1,m)]
    return result

def triangle(n):
    return {(x,y) for x in range(n) for y in range(n-x)}
def main():
    t,profile=depth(triangle(20),True)
    assert t==9 and all(max(l,r)>=8 for k,l,r in profile)
    # The empty case is deliberately removed from the 20-place attack.
    # Any eight-contact first test has 20 uncontacted positions. Choosing
    # arbitrary endpoints only among those forces this exact subproblem.
    print('All first-coordinate cuts (the second coordinate is symmetric)',profile)
    print('Miss attack, nonempty only',math.comb(28,8),'eight-contact sets, minimum depth after miss',t)
    pos={1,*range(20,28)}
    H={(x,y) for x,y in triangle(28) if any(x<=z<28-y for z in pos)}
    M={(x,y) for x,y in triangle(28) if x not in pos and 27-y not in pos}|{(28,28)}
    dh,dm=depth(H),depth(M)
    assert (dh,dm)==(8,8) and len(H|M)==407 and len(M)==191
    print('Nine-contact witness',sorted(z+1 for z in pos),'hit/miss/overlap',len(H),len(M),len(H&M),'depths',dh,dm)
    # A cardinality-only generalization fails, even when its hit leaf count fits.
    for P in itertools.combinations(range(28),9):
        T={(x,y) for x,y in triangle(28) if any(x<=z<28-y for z in P)}
        if len(T)<=256 and (d:=depth(T))>8:
            print('Failed strengthened claim',tuple(k+1 for k in P),'hit size',len(T),'hit depth',d)
            return
    raise AssertionError('Expected a failed hit branch')
def verify_faults():
    cases=json.loads(Path(__file__).with_name('audit.json').read_text())['census']
    def hit(P,n):
        return {(x,y) for x,y in triangle(n) if any(x<i<=n-y for i in P)}
    for m in cases[0]['masks']:
        A=hit(m,14)
        assert depth(A|{(14,14)})==6
        for z in triangle(14)-A:assert depth(A|{z})>6
    print('Independent 14-position additions, including empty, agree.')
    T=hit([1,2,3,4,5,6,7,8,28],28)
    delta={(i-1,28-j) for i,j in [(10,11),(10,13),(10,19),(10,20)]}
    assert depth(T|delta)==9
    print('Four-point hit obstruction depth',depth(T|delta))
    used=[m for m in cases[1]['masks'] if depth(hit(m,28)|{(9,17)})<=8]
    assert len(used)==6 and all(1 in m for m in used)
    print('Independent cost jump and six surviving masks confirmed.')

if __name__=='__main__':
    main()
    verify_faults()
