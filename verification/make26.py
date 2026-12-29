"""Regenerate five miss trees from the wiring and report definitions."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fixture26 import keep
from make_proof import Cert
c=Cert(112,13)
for w in range(5):
    s=sum(1<<k for k,(i,j) in enumerate(c.b.pts) if keep(w,i,j))
    c.claim(str(w),s,True)
    print('tree',w,s.bit_count(),len(c.pool),file=sys.stderr,flush=True)
print(json.dumps(dict(pool=c.pool,roots=c.roots),separators=(',',':')))
