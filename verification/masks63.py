"""Assemble the individual mask status after reproduce63.sh completes.
Columns are decimal, with suffix bit zero denoting site 81.
"""
from collections import Counter
from pathlib import Path
def read(path):
    a=list(map(int,Path(path).read_text().split()))
    assert len(set(a))==len(a)
    return set(a)
p=read('pri')
a={t:read('a'+str(t)) for t in (249,243,252)}
yes=read('positive')
assert len(yes)==11 and 12255472 in yes
assert all(a[t]<=p and all((x>>24)==255-t for x in a[t]) for t in a)
assert list(map(len,a.values()))==[1550,7315,49928] and len(p)==106421
def status(u,c,m):
    if m in yes:
        assert u==22 and c==14
        return 'lean_witness' if m==12255472 else 'additional_witness'
    if u==22:return 'unclassified'
    if c==14:return 'excluded_tree14'
    if m not in p:return 'excluded_clique'
    t=255-(m>>24)
    if m not in a[t]:return 'excluded_partition'
    if t==249:return 'excluded_tree15'
    return 'unclassified'
counts=Counter();days=Counter();seen=set()
with open('remaining-masks.tsv') as f,open('disposition63.tsv','w') as g:
    g.write(f.readline().strip()+'\tstatus\n')
    for line in f:
        u,c,m=map(int,line.split())
        assert m not in seen and not m&4 and 32-m.bit_count()==u and 24-(m&0xffffff).bit_count()==c
        seen.add(m);k=status(u,c,m);counts[k]+=1;days[u,c,m>>24,k]+=1
        g.write(line.strip()+'\t'+k+'\n')
assert p<=seen and yes<=seen and len(seen)==140924
assert counts['unclassified']==57694
assert sum(n for k,n in counts.items() if k.startswith('excluded'))==83219
for k,v in sorted(days.items()):print(*k,v)
print('total',len(seen))
for k,n in sorted(counts.items()):print(k,n)
