"""Regenerate the four miss trees and common hit tree, without a search log."""
from pathlib import Path
import sys, json
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from make_proof import Cert
def build():
    c=Cert(112,13)
    for i,row in enumerate(json.loads((base/'four.json').read_text())):
        g=set(map(tuple,row))
        c.claim(str(i),sum(1<<k for k,p in enumerate(c.b.pts) if p not in g),True)
        print('tree',i, len(c.pool),file=sys.stderr,flush=True)
    c.claim('hit',c.b.image([*range(1,10),*range(81,113)]),True)
    return dict(pool=c.pool,roots=c.roots)
if __name__=='__main__':
    print(json.dumps(build(),separators=(',',':')))
