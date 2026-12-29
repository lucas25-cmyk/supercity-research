"""Check all fixed-support extensions of the four printed lists."""
from itertools import combinations,product,chain
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from two_bits import E
P=set(range(81,85));Q={89,90,91,96,99};R=set(range(92,96))
X={105,106};Y={107,108};Z=set(range(109,113));J={103}
I=set(range(81,113))-P-Q-R-X-Y-Z-J
L={(89,91),(90,96),(91,96)}
def K(A):return set(combinations(sorted(A),2))
assert E==(set(product(P|Q,X))-{(99,106)} | (K(Q)-L) | {(81,83)},
           set(product(P|R|J,Y)) | K(R|J) | K(Y) | {(82,83)},
           set(product(Q|R,Z)) | K(Z) | L,K(I))
supports=[set(chain.from_iterable(g)) for g in E]
available={}
for j,S in enumerate(supports):
    for e in sorted(K(S)-set.union(*map(set,E))):
        if sum(bool(set(e)&B) for B in supports)>2:continue
        available.setdefault(e,[]).append(j)
assert sum(len(v)==1 for v in available.values())==6
assert sum(len(v)==2 for v in available.values())==4
probes=[set(e) | ({89,105} if i==1 else set()) for e,opts in available.items() for i in opts]
signatures=set();saturated=0
for config in product(*[[-1]+v for v in available.values()]):
    G=[set(g) for g in E]
    for e,c in zip(available,config):
        if c>=0:G[c].add(e)
    assert all(a.isdisjoint(b) for a,b in combinations(G,2))
    def read(D):return next(i for i,r in enumerate(G) if all(a not in D or b not in D for a,b in r))
    signatures.add(tuple(map(read,probes)))
    saturated+=(-1 not in config)
assert len(signatures)==5184 and saturated==16
print('PASS printed graph formulas and all 5184 distinct encoders, 16 maximal extensions')
