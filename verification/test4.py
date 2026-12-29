"""Independent exhaustion, adversarial controls and callback tests."""
import sys, itertools, math, json, random
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
import two_bits as t
assert __debug__
E=t.E
assert len(E)==4 and [len(r) for r in E]==[25,30,45,45]
assert all(81<=i<j<=112 for r in E for i,j in r)
S=[set(itertools.chain.from_iterable(r)) for r in E]
assert sorted(set.union(*S))==list(range(81,113))
mask=sum(1<<(i-81) for i in S[3])
assert mask==12255472
print('isolated mask',mask,'support sizes',list(map(len,S)))
from collections import Counter
sizes=Counter(len(set(itertools.chain.from_iterable(row))) for row in itertools.product(*E))
assert min(sizes)==7 and sum(sizes.values())==25*30*45*45
print('union histogram',dict(sorted(sizes.items())))
# A seven-site failure and a repeated advertised edge are deliberate negative controls.
F={81,83,82,89,91,85,86}
assert len(F)==7 and all(any({a,b}<=F for a,b in r) for r in E)
try:t.encode(F)
except ValueError:pass
else:raise AssertionError('accepted seven failures')
bad={81,83,89,91,85,86}
assert all(any({a,b}<=bad for a,b in r) for r in (E[0],E[1]|{(81,83)},E[2],E[3]))
assert t.encode(bad)==1
print('negative controls passed')
colors={e:w for w,row in enumerate(E) for e in row}
assert len(colors)==sum(map(len,E))
stats=[0]*4
for k in range(7):
    mult=sum(math.comb(9,j) for j in range(7-k))
    counts=[0]*4
    for D in itertools.combinations(range(81,113),k):
        bad=0
        for pair in itertools.combinations(D,2):
            w=colors.get(pair)
            if w is not None:bad|=1<<w
        assert bad<15
        word=((bad+1)&~bad).bit_length()-1
        counts[word]+=1
        if counts[word]<=5:assert t.encode(D)==word
    for i,n in enumerate(counts):stats[i]+=n*mult
assert sum(stats)==sum(math.comb(41,j) for j in range(7)) and min(stats)>0
print('all physical failure sets via right projection',sum(stats),stats)
for key in ['0','1','2','3','hit']:
    count=Counter()
    for pair in t.labels(key):
        path=[]
        def scan(i,j):
            assert 1<=i<=j<=112 and (i==1 or j==112)
            bit=any(i<=a<=j for a in pair)
            path.append(bit)
            return bit
        answer=t.read(0 if key=='hit' else int(key),key=='hit',scan)
        assert answer==pair and len(path)<=13
        count[len(path)]+=1
    print('tree',key,sum(count.values()),'depths',dict(sorted(count.items())))
def collision(word):
    # Insert one excluded label. Its transcript must reach a leaf already used.
    p=min(E[word])
    node=t.tree(str(word))
    while len(node)==4:
        a,b,y,n=node
        node=y if any(a<=i<=b for i in p) else n
    assert p!=node
    print('unlicensed pair',word,p,'would decode as',node)
for w in range(4):collision(w)
R=random.Random(12255472)
for _ in range(10000):
    D=R.sample(sorted(t.C),R.randint(0,6))
    S=R.sample(range(1,113),R.randint(0,112))
    r=t.simulate(D,S)
    assert r['readings']<=14 and r['answer']==((min(S),max(S)) if S else ())
for D,S in [([81,82,83,89,91,104],[81,83,104]),([81,82,83,89,91,104],[81,84,104]),([],[])]:
    print(json.dumps(t.simulate(D,S)))
print('PASS four reports, exact end scans, 10000 random activations')
