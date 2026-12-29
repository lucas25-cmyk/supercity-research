"""Reconstruct a 13-threshold witness on 109 sites using the bank solver."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from make_proof import Cert
c=Cert(109,13)
c.claim("109",c.b.all,True)
print(json.dumps(dict(pool=c.pool,roots=c.roots),separators=(',',':')))
