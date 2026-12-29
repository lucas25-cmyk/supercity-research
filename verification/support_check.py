"""Minimum counts for every accepted support of size at most twelve.
Usage: python -IB support_check.py < diagram
The DP can skip variables. On a minimum path all skipped variables can
be set to zero. For a size budget s this gives sharp *lower* bounds.
"""
from sys import stdin
from array import array
if not __debug__:raise RuntimeError('enable assertions')
root=int(stdin.readline())
V=array('B');L=array('I');R=array('I')
for i,line in enumerate(stdin):
    v,l,r=map(int,line.split())
    if i>=2:
        assert 81<=v<=112 and max(l,r)<i and l!=r
        assert all(j<2 or V[j]>v for j in (l,r))
    V.append(v);L.append(l);R.append(r)
assert root<len(V)
def bound(t):
    prev=bytearray([100])*len(V)
    ans=[]
    for s in range(13):
        dp=bytearray((100,0))
        for i in range(2,len(V)):
            dp.append(min(dp[L[i]],prev[R[i]]+(V[i]<=t)))
        ans.append(dp[root])
        prev=dp
    return ans
a=bound(112);b=bound(105)
assert a[:10]==[100]*10 and a[10:]==[10]*3 and b[10:]==[10,9,6]
print('Right support below 10 impossible')
for k in range(10,13):print('Budget',k,'minimum in 81..105',b[k])
for i in range(10,13):
    for j in range(i,13):
        for k in range(j,13):
            if i+j+k>32:continue
            assert b[i]+b[j]+b[k]>25
            print('Disjoint triple excluded',i,j,k,'requires',b[i]+b[j]+b[k],'of 25 sites')
