"""Positive certificates allowing one failure in a named group."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from make_proof import Cert
c=Cert(112,13)
for key,A in [('A',{86,87,88,92,99,100,101,102,103,104}),('B',{81,82,84,85,89,90,91,93,95,96,97})]:
    c.claim(key,sum(1<<idx for idx,(i,j) in enumerate(c.b.pts) if i==j or i not in A or j not in A),True)
print(json.dumps(dict(pool=c.pool,roots=c.roots),separators=(',',':')))
